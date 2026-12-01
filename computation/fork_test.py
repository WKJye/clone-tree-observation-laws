"""Optimal similar test of a given birth-rate ratio with unknown mutation probability."""

from fractions import Fraction as F
from math import comb

from selection import np_power


def conditional_counts(replicates, marks, fork_probability):
    """Law of (twice-mutated tumours, forks) given the total mark count."""
    law = {}
    w = F(fork_probability)
    for twice in range(max(0, marks-replicates), marks//2+1):
        once = marks - 2*twice
        configurations = comb(replicates, twice) * comb(replicates-twice, once) * 2**once
        mass = F(configurations, comb(2*replicates, marks))
        for forks in range(twice+1):
            law[twice, forks] = mass * comb(twice, forks) * w**forks * (1-w)**(twice-forks)
    return law


def similar_power(replicates, mutation, birth_ratio, alpha=F(1, 20)):
    """Power of the test chosen for birth_ratio, at the given true mutation rate."""
    u, ratio = F(mutation), F(birth_ratio)
    if replicates < 1 or not 0 < u < 1 or ratio <= 0:
        raise ValueError("require positive replication and birth ratio and mutation in (0,1)")
    power = F(0)
    for marks in range(2*replicates+1):
        null = conditional_counts(replicates, marks, F(1, 2))
        alt = conditional_counts(replicates, marks, 1/(1+ratio))
        conditional_power = np_power(list(null.values()), [alt[k] for k in null], 1, alpha)
        mass = comb(2*replicates, marks) * u**marks * (1-u)**(2*replicates-marks)
        power += mass * conditional_power
    return power


if __name__ == "__main__":
    print(f"optimal_similar_power={float(similar_power(8, F(1, 2), 2)):.9f}")
