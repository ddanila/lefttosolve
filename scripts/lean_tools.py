"""Locate installed Lean tools without invoking elan or fetching a toolchain."""
from pathlib import Path
import re
import shutil


def find_tool(command, root, *, path=None):
    executable = shutil.which(command, path=path)
    if executable or command not in {'lake', 'lean'}:
        return executable

    home = Path.home()
    pin = root / 'lean-toolchain'
    version = (re.fullmatch(r'leanprover/lean4:v([0-9][0-9A-Za-z.+-]*)', pin.read_text().strip())
               if pin.is_file() else None)
    if version:
        installed = home / '.elan' / 'toolchains' / f'leanprover--lean4---v{version[1]}' / 'bin'
        cached = home / '.cache' / 'lefttosolve-lean' / f'lean-{version[1]}-linux' / 'bin'
        return shutil.which(str(installed / command)) or shutil.which(str(cached / command))
    return None
