# Reproduce the measurements

Python and the C++/GMP helpers are grouped by experiment. From this folder run, for example,
`python replay.py midpoint /tmp/midpoint-replay` with a fresh destination. This reconstructs the original data and source layout, compares the published programs byte for byte and makes the commands in the original README directly usable. The other stage names are first-harmonic, signed-values and harmonic-lattice.

For RSA-280 run `python rsa280/midpoint.py` and `python rsa280/special_forms.py`. These require Python 3.11+, NumPy, SymPy, a C++17 compiler and GMP. The special-form run records the modulus residue for the Pollard computation and the ECM seed. For the two new quadratic exclusion certificates run `python certificates.py` with python-flint 0.9.0. It regenerates Instances.lean from the original integers and control products. Run the Lean project to check the resulting identities.
