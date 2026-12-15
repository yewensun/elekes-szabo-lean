"""Inventory the proof sources before the Lean and empty-kernel checks."""
from pathlib import Path
import hashlib
import re

ROOT = Path(__file__).resolve().parents[1]
modules = {'.'.join(p.relative_to(ROOT).with_suffix('').parts): p
           for folder in ('ES', 'ER', 'Statements') for p in (ROOT / folder).rglob('*.lean')}
modules['ES'] = ROOT / 'ES.lean'
files = [*modules.values(), ROOT / 'Audit.lean', *sorted((ROOT / 'external').glob('*.lean'))]
visited, queue = set(), ['ES']
while queue:
    mod = queue.pop()
    if mod in visited:
        continue
    visited.add(mod)
    queue.extend(re.findall(r'(?m)^import\s+((?:ES|ER|Statements)(?:\.\w+)+)', modules[mod].read_text()))
if sorted(set(modules) - visited):
    raise SystemExit(f'Unreachable: {sorted(set(modules) - visited)}')
for p in files:
    text = p.read_text(encoding='utf-8')
    code = re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S)
    if re.search(r'\b(sorry|admit|sorryAx|native_decide|ofReduceBool|ofReduceNat)\b', code):
        raise SystemExit(f'Unexpected placeholder or native decision in {p}')
    if re.search(r'(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*(?:axiom|axioms|unsafe|partial)\b', text):
        raise SystemExit(f'Unexpected declaration in {p}')
for name, expected in {
    'Statements/UniformBombieriLang.lean':'012e92e73d3e873298f4305af80a7bc5dc625330d974bb9219aaf308b637a0a7',
    'vendor/ReadProof.lean':'93eb2df13abd809e8ec040acc544d0030a01024cd47e7d2c27455f8debb97972',
}.items():
    if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
        raise SystemExit(f'Incorrect SHA-256 for {name}')
    print('Verified SHA-256', name, expected)
print('All local library modules reached from ES.lean:', len(visited))
print('Checked Lean sources (libraries, external proofs and checks):',len(files))
print('No placeholders, native decisions, unsafe or partial declarations or additional axioms found in those files.')
