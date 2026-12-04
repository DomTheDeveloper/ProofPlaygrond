# Generating a separating residue from the product

Dom the Developer · 3 December 2026

[Read the three-page report](../paper.pdf). The complete deterministic generator accepts any integer of at least two. For each composite it returns a residue, its verified proper gcd with the input and the complementary divisor. For two odd factors it also returns the green and orange coordinates for the recovered pair. On inputs with more than two prime factors a returned divisor may itself be composite.

## Run the Farey-first generator

```sh
python -m pip install -r requirements.txt
python generate.py 2911 --farey
```

This example emits 2788, with gcd 41 and complementary factor 71. Given 1037, the same command takes the complete fallback and returns 17 and 61. For separate complete comparisons use `--primitive` or `--balanced-first`. The optional wheel and translated-mask experiments have individual replay scripts.

[Cell construction](farey_cells.md) · [Menu counts and geometric lower bound](menu_geometry.md) · [Coprime weighted slopes](primitive_cover.md) · [Single congruence wheel](single_class_wheel.md) · [Translated-mask counting pilot](translated_mask.md) · [Benchmark records](COVER_BENCHMARKS.md)

## Run

Use Python 3.12 and python-flint 0.9.0. From the research directory run

```sh
python -m pip install -r requirements.txt
python generate.py 319
python generate.py --route 22369621
```

The first command after installation yields residue 99, gcd 11, complementary factor 29, and coordinates (20,9) and (9,20). The complete route takes work on the fifth-root scale in the input's numerical value and can require substantial memory. The following separate, bounded modes provide experiments on larger inputs.

```sh
python collision_generator.py 319 --r 8 --m 4 --j-cap 2 --base 2 --route
python smooth_signed.py 77 --cap 16 --D=-1 --bound 31 --seed 23746826
```

The signed sampler assumes a product of two distinct odd primes. Its width parameter bounds the search across exponent marks. The direct weighted window has explicit limits on slopes and giant steps. A bounded miss is a result for the specified menu and base. The complete driver additionally verifies all preprocessing and coverage conditions before returning a prime decision.

## Reproduce the measurements

```sh
python collision_generator_checks.py
python generator_trials.py complete --output new_complete.json
python generator_trials.py bounded --output new_bounded.json
python smooth_controls.py > new_smooth.json
python compare_72.py fifth
python compare_72.py fourth
```

The original 72-bit comparison used a separate process per method. Timings include the solver call; input generation and installing dependencies are outside the time. Resident memory is the peak for the process. These are individual runs. For the other experiments only fields explicitly recorded in the JSON files were measured.

| Material | Files |
|---|---|
| Complete generator, arithmetic proof and costs | [Entry point](generate.py), [preprocessor](generator_preprocess.py), [argument](preprocessing.md) |
| Weighted marks, public routing and batch evaluation | [Implementation](collision_generator.py), [routing and stream checks](collision_generator_checks.json) |
| Complete, bounded and 72-bit results | [Complete](complete_results.json), [bounded](bounded_results.json), [fifth-root](fifth72.json), [fourth-root](fourth72.json) |
| Signed smooth-order generator and constructed cases | [Implementation](smooth_signed.py), [theorem and certificates](smooth_signed_theorem.md), [results](smooth_results.json) |
| Distributional restriction for the scalar signed generator | [Coordinate probability bound](smooth_coordinate_barrier.md) |
| Machine-checked statements and build instructions | [Lean proof guide](../lean/README.md) |

The small-factor block, previous signed projection, helper modules and frozen ordinary inputs come from the [general residue sieve project](https://github.com/DomTheDeveloper/math/pull/363). Harvey's [fifth-root search](https://arxiv.org/abs/2010.05450) is the source of the complete weighted cover. Run `sha256sum -c SHA256SUMS` from the paper directory to verify the distribution.

## Paths forward

A polynomial-time generator must produce a separator at polynomial total bit cost for every composite. The local routing gcd reduces work for some slopes and the coordinate bound narrows which signed tests could help on ordinary balanced products. The complete weighted cover is the remaining exponential cost in this implementation.
