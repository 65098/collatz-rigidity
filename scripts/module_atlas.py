"""Index research sources and backlinks without running Lean or moving files."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / 'docs/modules.tsv'
ROOTS = ('External', 'Proofs', 'Snapshot', 'PaperI/lean', 'PaperII/lean', 'Supplements')
NOTES = ('clocks', 'counting', 'density', 'floors', 'trees', 'overview', 'history', 'audits')
LEAN_LINK = re.compile(r'\]\(([^()\n]+?\.lean)(?:#L\d+)?\)')


def inventory():
    output = subprocess.check_output(['git', 'ls-files', '-z'], cwd=ROOT)
    files = sorted(Path(name) for name in output.decode().split('\0') if name)
    refs = defaultdict(set)
    modules = {}
    for path in files:
        if path.suffix == '.lean' and str(path.parent) in ROOTS:
            modules[path] = 'Proofs.' + path.stem if path.parent == Path('Proofs') else path.stem
        if (path.suffix == '.md' and path.parent.parent == Path('docs')
                and path.parent.name in NOTES):
            for link in LEAN_LINK.findall((ROOT / path).read_text(encoding='utf-8')):
                resolved = (ROOT / path.parent / link).resolve()
                if resolved.is_relative_to(ROOT):
                    refs[resolved.relative_to(ROOT)].add(str(path))
    return modules, refs


def generate():
    modules, refs = inventory()
    stems = Counter(p.stem for p in modules)
    names = Counter(modules.values())
    atlas = (ROOT / 'docs/atlas.md').read_text(encoding='utf-8')
    rows = ['path\tmodule\tfamily\toverlap\tlinked_from']
    for path, name in modules.items():
        family = re.match('[A-Z]+[a-z0-9]*', path.stem)
        overlap = '-'
        if stems[path.stem] > 1:
            overlap = 'module' if names[name] > 1 else 'filename'
            if f'](../{path})' not in atlas:
                raise SystemExit(f'Document the duplicate filename in docs/atlas.md: {path}')
        rows.append('\t'.join([str(path), name, family[0] if family else path.stem,
                               overlap, ','.join(sorted(refs[path])) or '-']))
    print(f'{len(modules)} research files, {sum(n > 1 for n in stems.values())} repeated filenames, '
          f'{sum(n > 1 for n in names.values())} repeated module names')
    return ('\n'.join(rows) + '\n').encode()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Fail on a stale index without writing.')
    args = parser.parse_args()
    data = generate()
    if args.check:
        if not INDEX.exists() or INDEX.read_bytes() != data:
            raise SystemExit('Regenerate docs/modules.tsv with python3 scripts/module_atlas.py')
    else:
        INDEX.write_bytes(data)
