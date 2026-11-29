CXX ?= c++
PYTHON ?= python3
CXXFLAGS ?= -O2 -std=c++17

all: batch_centers fold vendor/moments.so

batch_centers: batch_centers.cpp
	$(CXX) $(CXXFLAGS) $< -o $@

fold: fold.cpp
	$(CXX) $(CXXFLAGS) $< -o $@ -lgmpxx -lgmp

vendor/moments.so: vendor/moments.cpp vendor/character_sieve.hpp
	$(CXX) $(CXXFLAGS) -fPIC -shared $< -o $@ -lgmp

.PHONY: all verify replay
verify: all
	$(PYTHON) verify.py

replay: all
	$(PYTHON) prepare.py
	$(PYTHON) all_classes.py generate
	$(PYTHON) relation_runs.py generate
	$(PYTHON) run.py centers
	$(PYTHON) run.py analytic
	$(PYTHON) run.py fold
	$(PYTHON) run.py pascal
	$(PYTHON) run.py score
	$(PYTHON) local_obstructions.py
	$(PYTHON) all_classes.py templates
	$(PYTHON) all_classes.py centers
	$(PYTHON) all_classes.py analytic
	$(PYTHON) all_classes.py score
	$(PYTHON) followup.py small
	$(PYTHON) followup.py wide
	$(PYTHON) followup.py units
	$(PYTHON) relation_runs.py medium
	$(PYTHON) relation_runs.py wide
	$(PYTHON) medium_extension.py
	$(PYTHON) worked.py
	$(PYTHON) verify.py
