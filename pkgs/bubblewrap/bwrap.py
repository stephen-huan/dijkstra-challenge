#!/usr/bin/env python3
"""
Spoof bubblewrap.
"""

import argparse
import os
import subprocess
import sys
from pathlib import Path

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--chdir", type=Path)
    parser.add_argument("--clearenv", action="store_true")
    parser.add_argument("--setenv", nargs=2, action="append")
    args, unknown = parser.parse_known_args()

    env = ({} if args.clearenv else os.environ) | dict(args.setenv)
    command = unknown[unknown.index("--") + 1 :]

    try:
        subprocess.run(command, cwd=args.chdir, env=env, check=True)
    except subprocess.CalledProcessError as e:
        sys.exit(e.returncode if 0 < e.returncode < 128 else 1)
