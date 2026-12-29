"""Use inside "lake env". Each Lean process replays one module from its imports."""
import os
import subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

def check(name):
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    proc = subprocess.run(['leanchecker','-v',name], env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding='utf-8')
    if proc.returncode:
        raise RuntimeError(f'{name} returned {proc.returncode}\n{proc.stdout}')
    return proc.stdout.strip()

if __name__ == '__main__':
    modules = sorted(f'{p.parent.name}.{p.stem}' for root in ('PesinBridge', 'InvariantGraphs')
                     for p in Path(root).glob('*.lean'))
    if len(modules) < 20:
        raise RuntimeError('Run from the root of the extracted project.')
    with ThreadPoolExecutor(max_workers=int(os.environ.get('REPLAY_JOBS', '1'))) as pool:
        for msg in pool.map(check, modules):
            print(msg, flush=True)
    print(f'PASS. Replayed {len(modules)} modules from their imports.')
