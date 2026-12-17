#!/usr/bin/env python3
"""Regenerate the candidate cube-cycle labels used in Octahedron.lean.

This small program is optional. Its output is untrusted until checked by Lean.
It uses exact integers and Booleans, with no third-party dependencies.
"""
import argparse
import ast
import itertools
from pathlib import Path
import re


def read_instance():
    source = (Path(__file__).resolve().parents[1] / "Octahedron.lean").read_text(
        encoding="utf-8"
    )
    endpoints = []
    for name in ("edgeLeft", "edgeRight", "direction"):
        match = re.search(rf"def {name}[^:=]*:[^=]*:=\s*!(\[[^\]]+\])", source)
        if match is None:
            raise SystemExit(f"missing Lean table: {name}")
        endpoints.append(ast.literal_eval(match[1]))
    m = re.search(r"def cubeCycles.*?:=\s*(\[\[.*?\]\])", source, re.S)
    cycles = ast.literal_eval(m[1])
    edges = list(zip(*endpoints, strict=True))
    assert len(edges) == 12 and len(cycles) == 28
    assert all(v ^ u == 1 << d for u, v, d in edges)
    return edges, cycles, source


def usable(cycle, edges, bits):
    labels = set()
    seen_vertices = set()
    for e in cycle:
        left, right, direction = edges[e]
        first, second = [d for d in range(3) if d != direction]
        if not bits[e]:
            first, second = second, first
        a, b = (left, first), (right, second)
        if a in labels or b in labels:
            return False
        labels.update((a, b))
        seen_vertices.update((left, right))
    return bool(cycle) and len(seen_vertices) == len(cycle)


def best_cycle(cycles, edges, bits):
    return min(
        (i for i, cycle in enumerate(cycles) if usable(cycle, edges, bits)),
        key=lambda i: (len(cycles[i]), i),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare against Lean")
    args = parser.parse_args()
    edges, cycles, source = read_instance()
    choices = [
        best_cycle(cycles, edges, bits)
        for bits in itertools.product((False, True), repeat=12)
    ]
    blocks = [choices[i : i + 128] for i in range(0, len(choices), 128)]
    if not args.check:
        for i, block in enumerate(blocks):
            print(f"{i}: {block}")
        return
    observed = {
        int(idx): ast.literal_eval(data)
        for idx, data in re.findall(
            r"private theorem checkChunk(\d+) : cubeSearch 7 \[[^\]]+\] = true := by"
            r"\s+apply verifyChunk \(ids:=(\[[^\]]+\])\)",
            source,
        )
    }
    assert len(observed) == len(blocks)
    for i, block in enumerate(blocks):
        if observed.get(i) != block:
            raise SystemExit(f"witness mismatch in block {i}")
    print(f"{len(choices)} cube-orientation witnesses agree across {len(blocks)} blocks")


if __name__ == "__main__":
    main()
