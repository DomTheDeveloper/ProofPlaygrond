CXX ?= c++
CXXFLAGS ?= -O3 -std=c++17

all: moments.so regulator.so harmonics.so

moments.so: moments.cpp character_sieve.hpp
	$(CXX) $(CXXFLAGS) -fPIC -shared moments.cpp -lgmp -o moments.so

check: all
	python3 kernel.py
	python3 benchmark.py --verify
	python3 check_extension.py
	python3 check_jumps.py

regulator.so: regulator_native.cpp
	$(CXX) $(CXXFLAGS) -fPIC -shared regulator_native.cpp -lgmp -o regulator.so

harmonics.so: smooth_harmonics.cpp
	$(CXX) $(CXXFLAGS) -fPIC -shared smooth_harmonics.cpp -lgmp -o harmonics.so
