#!/usr/bin/env python3
"""Audit the distribution and optionally rebuild and replay every Lean module."""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
REQUIRED = {'P80.universal', 'P80.Device.fullRank', 'P80.Example.achievable',
            'P80.Example.attained', 'P80.Example.analyzerBound', 'P80.reduceToFullRank'}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def inventory():
    names = set()
    modules = {'P80'}
    for source in sorted(ROOT.glob('P80/*.lean')) + [ROOT / 'P80.lean', ROOT / 'AxiomCheck.lean']:
        text = source.read_text(encoding='utf-8')
        require(not re.search(r'\b(?:s[o]rry|a[d]mit|native[_]decide|axiom|unsafe)\b', text),
                f'Forbidden declaration or proof shortcut: {source.name}')
        if source.parent.name == 'P80':
            modules.add('P80.' + source.stem)
        namespace = []
        for line in text.splitlines():
            if line.startswith('namespace '):
                namespace.append(line.split()[1])
            elif line.startswith('end '):
                require(namespace.pop() == line.split()[1], 'Unexpected namespace')
            elif line.startswith(('theorem ', 'lemma ')):
                names.add('.'.join(namespace + [line.split()[1]]))
    checks = (ROOT / 'AxiomCheck.lean').read_text(encoding='utf-8')
    audited = re.findall(r'^#print axioms (\S+)$', checks, re.M)
    require(REQUIRED <= names and sorted(names) == sorted(audited), 'Axiom check coverage mismatch')
    require('example : P80.UniversalBound := P80.universal' in checks.splitlines(),
            'Missing universal theorem type check')
    return names, modules


def audit(text, names, modules):
    require(not re.search(r'\b(?:warning|error):', text, re.I), 'Lean diagnostic found')
    results = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", text, re.M)
    require(sorted(name for name, _ in results) == sorted(names), 'Missing or extra theorem reports')
    for name, dependencies in results:
        used = set(dependencies.split(', '))
        require(used <= ALLOWED, f'Unexpected dependencies for {name}: {used}')
        if name in REQUIRED:
            require(used == ALLOWED, f'Unexpected dependency change for {name}')
    replayed = re.findall(r'^replaying (\S+)$', text, re.M)
    require(sorted(replayed) == sorted(modules), 'Incomplete, extra or duplicate module replay')
    require('Build completed successfully' in text, 'No successful build recorded')
    print(f'Checked {len(names)} theorem reports and {len(modules)} replay entries.')


def run(*command):
    process = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, check=False)
    print(process.stdout, end='', flush=True)
    process.check_returncode()
    return process.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--offline', action='store_true', help='inspect saved output instead of running Lean')
    options = parser.parse_args()
    files = {'./' + name for name in ('P80.lean', 'AxiomCheck.lean', 'README.md', 'main.tex',
             'main.pdf', 'verify.py', 'lean_verification_output.txt', 'lakefile.toml',
             'lake-manifest.json', 'lean-toolchain')}
    files.update('./P80/' + source.name for source in ROOT.glob('P80/*.lean'))
    for line in (ROOT / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        expected, filename = line.split('  ', 1)
        require(filename in files, f'Unexpected or duplicate manifest entry: {filename}')
        files.remove(filename)
        actual = hashlib.sha256((ROOT / filename).read_bytes()).hexdigest()
        require(actual == expected, f'Checksum mismatch: {filename}')
    require(not files, f'Missing manifest entries: {sorted(files)}')
    names, modules = inventory()
    saved = (ROOT / 'lean_verification_output.txt').read_text(encoding='utf-8')
    require(saved.startswith('Lean (version 4.35.0,'), 'Wrong saved Lean version')
    require(saved.rstrip().endswith('Replay-complete'), 'Incomplete saved replay')
    audit(saved, names, modules)
    if not options.offline:
        output = run('lake', 'build')
        output += run('lake', 'env', 'lean', 'AxiomCheck.lean')
        output += run('lake', 'env', 'leanchecker', '--verbose', 'P80')
        audit(output, names, modules)
    print('Saved transcript verified.' if options.offline else 'Live Lean replay verified.')
    print('P80.universal and P80.Example.achievable: sharp bound 5/8.')


if __name__ == '__main__':
    main()
