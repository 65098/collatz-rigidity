"""Identify project files in a Git checkout or a clean release extraction."""
import os
from pathlib import Path
import subprocess


def project_files(root: Path) -> set[Path]:
    # A worktree can have a .git file. Do not discover unrelated parent repos.
    if (root / '.git').exists():
        names = subprocess.check_output(['git', 'ls-files', '-z'], cwd=root)
        return {Path(os.fsdecode(name)) for name in names.split(b'\0') if name}

    # Release assets have no Git metadata. Ignore only generated directories
    # and caches, keeping .github and the rest of the shipped source tree.
    files = set()
    ignored = {'.git', '.lake', '.build', '__pycache__', 'dist'}

    def fail(error):
        raise error

    for directory, dirs, names in os.walk(root, onerror=fail):
        dirs[:] = [d for d in dirs if d not in ignored]
        relative = Path(directory).relative_to(root)
        files.update(relative / name for name in names)
    return files
