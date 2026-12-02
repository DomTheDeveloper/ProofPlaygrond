"""An N-only regression tree for the sum and a fixed, out-of-range validation."""
from math import floor, isqrt, sqrt
import json
import numpy as np

from .data import write_rows
from .residues import project_sum

FEATURES = ("bit length", "N mod 7", "N mod 24", "root fraction bin")


def public_features(n):
    root = isqrt(n)
    return (n.bit_length(), n % 7, n % 24, isqrt(256*n) - 16*root)


def fit_tree(features, targets, depth=2):
    """Greedy squared-error splits, ties broken by column and threshold."""
    mean = float(targets.mean())
    leaf = {"mean": mean, "training_pairs": len(targets)}
    if depth == 0:
        return leaf
    best_error = float(np.sum((targets - mean)**2))
    split = None
    for col in range(len(FEATURES)):
        for threshold in np.unique(features[:, col])[:-1]:
            left = features[:, col] <= threshold
            if min(left.sum(), (~left).sum()) < 32:
                continue
            a, b = targets[left], targets[~left]
            error = float(np.sum((a-a.mean())**2) + np.sum((b-b.mean())**2))
            if error < best_error:
                best_error = error
                split = col, int(threshold), left
    if split is None:
        return leaf
    col, threshold, left = split
    return {"feature": FEATURES[col], "at_most": threshold,
            "yes": fit_tree(features[left], targets[left], depth-1),
            "no": fit_tree(features[~left], targets[~left], depth-1)}


def predict_ratio(tree, n):
    features = dict(zip(FEATURES, public_features(n)))
    while "feature" in tree:
        side = "yes" if features[tree["feature"]] <= tree["at_most"] else "no"
        tree = tree[side]
    return tree["mean"]


def evaluate_tree(pairs, out):
    # Below 2,000,000 balance implies p < 2,000, so the catalogue's p cut
    # removes no pairs from either the training or validation interval.
    train = [(p, q) for p, q in pairs if p*q < 1_000_000]
    test = [(p, q) for p, q in pairs if 1_000_000 <= p*q < 2_000_000]
    targets = np.array([(p+q)/sqrt(p*q) for p, q in train])
    tree = fit_tree(np.array([public_features(p*q) for p, q in train]), targets)
    model = {"target": "(p+q)/sqrt(N)", "training_N_exclusive": 1_000_000,
             "test_N_interval": [1_000_000, 2_000_000], "minimum_leaf": 32,
             "maximum_depth": 2, "tree": tree}
    (out/"geniustree.json").write_text(json.dumps(model, indent=2, allow_nan=False)+"\n")
    mean = float(targets.mean())
    models = {"interval midpoint": lambda n: (2+3/sqrt(2))/2,
              "training mean": lambda n: mean, "depth-two tree": lambda n: predict_ratio(tree, n)}
    scores = []
    for name, estimate in models.items():
        for constraint in ("even", "modulo 24"):
            errors = []
            for p, q in test:
                n = p*q
                prediction = estimate(n)*sqrt(n)
                estimated_sum = (2*floor(prediction/2 + .5) if constraint == "even"
                                 else project_sum(prediction, n))
                errors.append(abs(estimated_sum-p-q))
            scores.append(dict(model=name, constraint=constraint,
                               train_pairs=0 if name == "interval midpoint" else len(train),
                               test_pairs=len(test), sum_mae=sum(errors)/len(test),
                               exact_sums=errors.count(0), exact_pct=100*errors.count(0)/len(test)))
    write_rows(out/"held-out-sums.csv", scores)
    return scores


def partition_groups(panel, signatures, out):
    """Compare exact ordered equality partitions (including every input)."""
    members = {}
    for row, signature in zip(panel, signatures, strict=True):
        members.setdefault(signature, []).append(row)
    groups = []
    for number, group in enumerate(members.values(), 1):
        representative = group[0]
        groups.append(dict(group=number, members=len(group),
                           distinct_values=representative["distinct"],
                           ids=" ".join(r["id"] for r in group),
                           representative=representative["formula"]))
    write_rows(out/"partition-classes.csv", groups)
    return len(groups)
