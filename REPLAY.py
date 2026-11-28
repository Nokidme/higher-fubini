#!/usr/bin/env python3
"""Check packaged sources in a fresh copy with Agda 2.6.4.3.

Usage: python3 REPLAY.py --agda /absolute/path/to/agda
Requires Python 3 and an independently installed Agda executable. No compiler,
network access, user library registration or prebuilt interfaces are required.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import threading
import time

BASE = Path(__file__).resolve().parent
PIN = 'd69d74c8da03c70325718f96d578d51b622e1dbf'
DEFAULT_ROOTS = ['GeneralFubini', 'GenericLowDimensional', 'GenericChecks', 'ColdMixedReproduction', 'GenericBoundedFubini']

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--agda', default=os.environ.get('AGDA', 'agda'))
    parser.add_argument('--roots', nargs='+', default=DEFAULT_ROOTS)
    parser.add_argument('--limit', type=int, default=900, help='Agda time limit in seconds')
    args = parser.parse_args()
    if args.limit <= 0:
        parser.error('--limit must be positive')
    executable = shutil.which(args.agda)
    if executable is None:
        parser.error('Agda executable not found; pass --agda /absolute/path/to/agda')
    executable = str(Path(executable).resolve())
    version = subprocess.check_output([executable, '--version'], text=True).strip()
    if version != 'Agda version 2.6.4.3':
        parser.error('Expected Agda version 2.6.4.3; found ' + version)
    for root in args.roots:
        if not root.isidentifier() or not (BASE / 'src' / (root + '.agda')).is_file():
            parser.error('Unknown module root: ' + root)
    expected = json.loads((BASE / 'SOURCE-SHA256.json').read_text())
    actual = {str(p.relative_to(BASE)): digest(p)
              for folder in ('src', 'cubical')
              for p in sorted((BASE / folder).rglob('*.agda'))}
    if actual != expected:
        parser.error('Packaged Agda sources do not match SOURCE-SHA256.json')
    runs = BASE / 'replay-runs'
    runs.mkdir(exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix='cold-', dir=runs))
    for folder in ('src', 'cubical'):
        shutil.copytree(BASE / folder, run / folder,
                        ignore=shutil.ignore_patterns('*.agdai', '.git', '_build'))
    (run / 'home').mkdir()
    umbrella = '{-# OPTIONS --cubical --safe #-}\nmodule ColdPackageReproduction where\n'
    umbrella += ''.join('import ' + root + '\n' for root in args.roots)
    target = run / 'ColdPackageReproduction.agda'
    target.write_text(umbrella)
    if list(run.rglob('*.agdai')):
        raise RuntimeError('Fresh-copy guarantee failed')
    env = os.environ.copy()
    env['HOME'] = str(run / 'home')
    for key in ('AGDA_DIR', 'AGDA_LIBRARIES'):
        env.pop(key, None)
    command = [executable, '--cubical', '--safe', '--no-libraries', '--ignore-interfaces',
               '-i', str(run), '-i', str(run / 'src'), '-i', str(run / 'cubical'), str(target)]
    record = {'agda_version': version, 'agda_binary_sha256': digest(Path(executable)),
              'cubical_commit': PIN, 'roots': args.roots,
              'initial_source_interfaces': 0, 'command': command,
              'run_directory': str(run), 'time_limit_seconds': args.limit}
    (run / 'MANIFEST.json').write_text(json.dumps(record, indent=2) + '\n')
    print('Fresh package replay:', run, flush=True)
    started = time.monotonic()
    stop = threading.Event()
    expired = threading.Event()
    last = ['Starting Agda']
    def progress():
        while not stop.wait(30):
            print('Replay progress:', last[0], flush=True)
    monitor = threading.Thread(target=progress, daemon=True)
    monitor.start()
    with (run / 'check.log').open('w') as log:
        process = subprocess.Popen(command, env=env, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, bufsize=1)
        def terminate():
            expired.set()
            print('Replay reached its time limit.', flush=True)
            process.kill()
        timer = threading.Timer(args.limit, terminate)
        timer.start()
        for line in process.stdout:
            log.write(line)
            log.flush()
            last[0] = line.strip()
        code = process.wait()
        timer.cancel()
    stop.set()
    monitor.join()
    record.update(exit_code=code, elapsed_seconds=time.monotonic() - started,
                  timeout=expired.is_set())
    (run / 'RESULT.json').write_text(json.dumps(record, indent=2) + '\n')
    print('Replay exit:', code, flush=True)
    print('\n'.join((run / 'check.log').read_text().splitlines()[-16:]), flush=True)
    return code

if __name__ == '__main__':
    raise SystemExit(main())
