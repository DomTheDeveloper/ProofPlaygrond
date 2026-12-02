# Reverse-route atlas: reproducible code

By **Dom the Developer**.

Python 3.10 or newer; standard library only. Prime-pair experiments are bounded
to operands below 256. They enumerate known small pairs and study route geometry
and algebraic representations.

From the repository root:

```sh
python3 problems/rsa/code/reverse-route-atlas/reproduce.py
```

This rebuilds every catalog record and all 1,632,333 explicit paths through
five-bit slots, then runs the schedule, bit-identity, Boolean interpolation,
and rational interpolation audits. Results and logs go to
`problems/rsa/artifacts/reverse-route-atlas`.

`--skip-path-rebuild` retains the committed path files and reruns the other
audits. The receipt records actual scripts, elapsed times, source hashes, and
explicitly unmeasured resources.

The complete schedule search checks every bit permutation at widths three and
four. Its positive three-bit construction has 17 active one-bit transitions,
23 occupied words, and at most four steps to the packed factors. Runtime uses
the current word only; construction used known small pairs.

See the [paper](../../papers/reverse-route-atlas/) and
[Lean project](../../lean/projects/reverse-route-atlas/) for formal scope.
