"""Cross-check snapshot metadata. Optionally prepare files for a tagged release."""
import argparse
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--tag', help='Require this exact tag and emit notes under dist/')
args = parser.parse_args()


def read(name):
    return (root / name).read_text(encoding='utf-8')


version = re.findall(r'^version: "(\d+\.\d+\.\d+)"$', read('CITATION.cff'), re.M)
if len(version) != 1:
    raise SystemExit('Expected exactly one numeric CFF version')
version = version[0]
tag = 'v' + version
if args.tag is not None and args.tag != tag:
    raise SystemExit(f'Tag mismatch, expected {tag}')
url = 'https://github.com/65098/collatz-conjecture'
checks = {
    'lakefile.lean': [f'package «collatz-research» where version := v!"{version}"'],
    'downstream/lakefile.lean': [f'package «collatz-papers» where version := v!"{version}"'],
    'CITATION.cff': [f'url: "{url}/tree/{tag}"'],
    'CITATION.bib': [f'Software, version {version}', f'{url}/tree/{tag}'],
    'README.md': [f'{url}/releases/tag/{tag}', '(PaperII/LICENSE.md)'],
    'README.zh-CN.md': [f'{url}/releases/tag/{tag}', '(PaperII/LICENSE.md)'],
    'docs/citing.md': [f'Software, {tag}', '(../PaperII/LICENSE.md)'],
}
for name, tokens in checks.items():
    for token in tokens:
        if token not in read(name):
            raise SystemExit(f'{name} missing {token}')
notes = read('CHANGELOG.md').split('\n## ', 1)[0].strip()
if not notes.startswith(f'## {tag} · '):
    raise SystemExit('The newest changelog entry must match the package')
if args.tag:
    out = root / 'dist'
    out.mkdir(exist_ok=True)
    (out / 'release-notes.md').write_text(notes + '\n')
    (out / 'MANUSCRIPTS.md').write_text(f"""# Manuscript attribution for {tag}

Both manuscripts are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Credit the respective author, link to the source and license, and indicate changes.

- Multiplicative-rigidity.pdf — 65098, [Paper I]({url}/tree/{tag}/PaperI).
- Asymptotic-multiplicative-structure.pdf — Zhao Lianghuai, [Paper II]({url}/tree/{tag}/PaperII).

Original code uses [MIT]({url}/blob/{tag}/LICENSE). Third-party terms remain in force.
See the [citation guide]({url}/blob/{tag}/docs/citing.md) for details and AI disclosure.
""")
print(f'Release metadata matches {tag}')
