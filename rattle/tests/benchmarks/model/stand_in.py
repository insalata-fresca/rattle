#!/usr/bin/env python3
# Copyright 2026 Open Rattle contributors
# SPDX-License-Identifier: Apache-2.0
"""Stands in for a model, to try run.py and the tasks with no model at all: it reads a prompt on standard input and prints the
known answer of its task from answers/, which only this file reads."""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
prompt = sys.stdin.buffer.read().decode("utf-8")
tasks = json.loads((HERE / "tasks.json").read_text(encoding="utf-8"))
name, = (name for name, task in tasks.items() if f"Write the body of `{task['function'].replace('impl-', '')}`," in prompt)
sys.stdout.buffer.write((HERE / "answers" / f"{name}.md").read_bytes())
