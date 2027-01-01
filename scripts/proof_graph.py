"""Trace local constants in compiled papers inside their verified Lean environments."""
from pathlib import Path
import re
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / 'docs/graphs'
PROBE = r"""
open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [MODULES]
  let mut seen := 0
  let mut rows := #[]
  let refs (e : Expr) : String := Id.run do
    let mut refs := #[]
    for n in e.getUsedConstants do
      if let some idx := env.getModuleIdxFor? n then
        if modules.contains env.header.moduleNames[idx.toNat]! then
          refs := refs.push n.toString
    return String.intercalate " " refs.toList
  for m in env.header.moduleNames, data in env.header.moduleData do
    if modules.contains m then
      seen := seen + 1
      for ci in data.constants do
        let some idx := env.getModuleIdxFor? ci.name | continue
        unless env.header.moduleNames[idx.toNat]! == m do continue
        let kind := if ci.isTheorem then "theorem" else "other"
        let body := ((ci.value? true).map refs).getD ""
        rows := rows.push (String.intercalate "\t" [m.toString, ci.name.toString, kind, refs ci.type, body])
  unless seen == modules.length do throwError "Missing modules"
  IO.FS.writeFile "graph.tsv" (String.intercalate "\n" rows.toList)
"""


def trace(sources, lean):
    names = sorted(sources)
    with tempfile.TemporaryDirectory() as temp:
        probe = Path(temp, 'TracePaper.lean')
        probe.write_text('import Lean\n' + ''.join(f'import {n}\n' for n in names)
                         + PROBE.replace('MODULES', ', '.join('`' + n for n in names)))
        subprocess.run([lean, '-DwarningAsError=true', probe.name], cwd=temp, check=True)
        rows = Path(temp, 'graph.tsv').read_text().splitlines()
    graph = {}
    for row in rows:
        mod, name, kind, statement, value = row.split('\t')
        if name in graph:
            raise SystemExit(f'Duplicate constant {name}')
        graph[name] = sources[mod], kind, sorted(set(statement.split())), sorted(set(value.split()))
    return graph


def validate_diagrams(paper, graph):
    title = {'PaperI': 'Paper I', 'PaperII': 'Paper II'}[paper]
    section = (OUTPUT / 'README.md').read_text().split('\n## ' + title + '\n')[1].split('\n## ')[0]
    blocks = re.findall(r'```mermaid\nflowchart TD\n(.*?)```', section, re.S)
    if not blocks:
        raise SystemExit(f'Missing diagrams for {paper}')
    for block in blocks:
        nodes = {}
        for line in block.strip().splitlines():
            match = re.fullmatch(r'(\w+)\["([\w.]+)"\]', line.strip())
            if match:
                node, name = match.groups()
                if node in nodes or name not in graph or graph[name][1] != 'theorem':
                    raise SystemExit(f'Invalid diagram node: {line}')
                nodes[node] = name
            else:
                left, right = line.strip().split(' --> ')
                if nodes[left] not in graph[nodes[right]][3]:
                    raise SystemExit(f'No direct reference: {nodes[left]} -> {nodes[right]}')


def main(paper, lean):
    files = [line.split()[1] for line in (ROOT / paper / 'sources.sha256').read_text().splitlines()]
    graph = trace({Path(f).stem: f for f in files}, lean)
    validate_diagrams(paper, graph)
    rows = ['source\tdeclaration\tkind\ttype_refs\tvalue_refs']
    for n, (path, kind, stmt, body) in sorted(graph.items()):
        rows.append('\t'.join([path, n, kind, ' '.join(stmt) or '-', ' '.join(body) or '-']))
    out = OUTPUT / (paper + '.tsv')
    text = '\n'.join(rows) + '\n'
    if os.environ.get('UPDATE_PROOF_GRAPHS') == '1':
        out.write_text(text)
    elif out.read_text() != text:
        raise SystemExit(f'Stale {out.name}')
    print(f'{paper} graph: {len(graph)} declarations', flush=True)


if __name__ == '__main__':
    main(*sys.argv[1:])
