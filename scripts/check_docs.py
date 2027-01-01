"""Check repository-local inline links, section anchors and research navigation."""
from pathlib import Path
from urllib.parse import unquote, urlsplit
import os
import re
import subprocess

root = Path(__file__).resolve().parents[1]
os.chdir(root)
files = {Path(p) for p in subprocess.check_output(
    ['git', 'ls-files', '-z'], text=True).split('\0') if p}
targets = files | {parent for f in files for parent in f.parents}
errors = []
count = 0
index = set()
for f in sorted(files):
    if f.suffix not in {'.md', '.tsv'}:
        continue
    for i, line in enumerate(f.read_text().splitlines(), 1):
        for match in re.finditer(r'\]\(([^()\n]+)\)', line):
            link = urlsplit(match[1])
            if link.scheme or link.netloc:
                continue
            path = Path(os.path.normpath(f.parent / unquote(link.path))) if link.path else f
            if f == Path('docs/README.md'):
                index.add(path)
            count += 1
            if path not in targets:
                errors.append(f'{f}:{i} missing {path}')
            elif link.fragment and path in files:
                anchor = unquote(link.fragment)
                body = path.read_text().splitlines()
                if path.suffix == '.md' and not re.fullmatch(r'L\d+', anchor):
                    slugs = {re.sub(r'[^\w -]', '', h.lower()).replace(' ', '-')
                             for s in body if (h := re.sub(r'^#+ +', '', s)) != s}
                    if anchor not in slugs:
                        errors.append(f'{f}:{i} unknown heading {anchor}')
                elif re.fullmatch(r'L\d+', anchor) and not 1 <= int(anchor[1:]) <= len(body):
                    errors.append(f'{f}:{i} unknown line {anchor}')
for f in sorted(files - index):
    if f.match('docs/*/*.md'):
        errors.append(f'Missing from docs/README.md: {f}')
if errors:
    raise SystemExit('\n'.join(errors))
print(f'Checked {count} repository links and the research index')
