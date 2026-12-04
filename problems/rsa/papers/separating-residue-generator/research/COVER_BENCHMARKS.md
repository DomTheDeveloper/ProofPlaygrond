# Complete and bounded cover runs

Use Python 3.12, python-flint 0.9.0 and the generator modules from this release. Place the trial scripts beside the modules and orbit_controls.json, or use the directory options shown by `--help`. The source directory for the primitive, wheel and Farey modules defaults to the script directory. For the archived-baseline timings, pass the previous generator's directory with `--baseline-dir` and its shared helpers with `--support-dir`. The current engine's default baseline mode is also available for replay.

```sh
python cover_trials.py exhaustive --output replay-exhaustive.json
python cover_trials.py public72 --output replay-primitive72.json
python cover_trials.py fresh64 --output replay-primitive64.json
python cover_trials.py farey72 --output replay-farey72.json
python cover_trials.py farey64 --output replay-farey64.json
python cover_trials.py farey76 --output replay-farey76.json
python cover_trials.py additional72 --output replay-phased-wheel72.json
python cover_trials.py additional64 --output replay-phased-wheel64.json
python cover_trials.py feasible76 --output replay-other76.json
python expanded_controls.py > replay-controls.json
```

Each timed complete call ran in a separate interpreter and active benchmark solvers were executed sequentially. Counts and RSS are attached to each numerical record. Timings exclude fixture generation and label verification. Each success was checked by gcd of the reported residue and direct multiplication. The 64-bit and 76-bit products come from explicitly seeded independently drawn candidate primes, certified by trial division. The 72-bit product is the pre-existing public control. No solver received factor labels. Shared-host contention and killed processes affect comparisons, especially at 72 bits. A SIGKILL carries no time, memory or speed ratio for the interrupted solver.

| Suite | Records |
|---|---|
| Small classification and fixed-window census | exhaustive.json |
| 72-bit baseline versus primitive, 3 completed crossover pairs | public72.json |
| Four 64-bit baseline versus primitive crossover pairs | fresh64.json |
| 72-bit baseline versus Farey, 3 Farey completions and 3 baseline signals in the repeated series | farey72.json |
| Initial partly completed crossover and 76-bit attempted baseline | interrupted_runs.json |
| Four 64-bit baseline versus Farey crossover pairs, all completed | farey64.json |
| 76-bit Farey; additional variants on 64, 72 and 76 bits | farey76.json, additional64.json, additional72.json, feasible76.json |
| Four fixed bounded menus on nine ordinary 512–8192-bit controls | expanded_controls.json |

At 72 bits one direct baseline/Farey pair completed in the initial series before the next baseline was stopped by signal 9. Its records verify 10.190721 s/437232 KiB and 1.001425 s/61500 KiB. For the four 64-bit paired comparisons every call finished. Reported peak RSS is Linux ru_maxrss in KiB, inclusive of interpreter memory. Large-input fixed menus use base 2, 32 baby steps, and at most two giant steps per retained row. Verifying the raw cap-2 menu for every multiplier product up to 100 independently checked a superset of every tested difference on those inputs.
