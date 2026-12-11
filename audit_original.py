"""Reproduce the TM5 parity witness and, optionally, the original Python failure."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

from construct import construct
from verify import verify


ORIGINAL_SHA256 = "c36863e8ffd196800055e9180875c6aeb4d16136db74938da087aa894419b239"


def check_parity_witness():
    edges = [(0, 1), (0, 2), (0, 3)]
    labels = [1, 0, 2, 3]
    leaves = [360] * 4
    N = len(leaves) + sum(leaves)
    degrees = [3, 1, 1, 1]
    differences = [abs(labels[a] - labels[b]) for a, b in edges]
    X = set(range(N)) - set(labels)
    D = set(range(1, N)) - set(differences)
    residual = (sum(D) - sum(X) - sum(q * f for q, f in zip(leaves, labels))) % 2
    weighted = sum((d + q - 1) * f for d, q, f in zip(degrees, leaves, labels)) % 2
    assert differences == [1, 1, 2] and residual == 1 and weighted == 0
    print("Original Lemma 1 witness: residual parity 1, weighted core parity 0.")


def original_failure(path, edges, leaves):
    if hashlib.sha256(path.read_bytes()).hexdigest() != ORIGINAL_SHA256:
        raise ValueError("original constructor SHA-256 mismatch")
    spec = importlib.util.spec_from_file_location("tm5_original", path)
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    try:
        original.construct_graceful_labeling(len(leaves), edges, leaves)
    except AssertionError as error:
        if str(error) != "Expected unique unit vertex with c=1, found [].":
            raise
        print(f"Original constructor failed: {error}")
    else:
        raise AssertionError("the original constructor unexpectedly returned")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", type=Path, help="path to the archived TM5 constructor")
    args = parser.parse_args()
    check_parity_witness()
    path = Path(__file__).with_name("examples") / "original-unit-failure.json"
    instance = json.loads(path.read_text(encoding="utf-8"))
    edges = instance["edges"]
    leaves = instance["leaf_counts"]
    if args.original:
        original_failure(args.original, edges, leaves)
    N = verify(edges, leaves, construct(edges, leaves))
    assert N == 4351
    print(f"Replacement verified on the original failure instance ({N} vertices).")


if __name__ == "__main__":
    main()
