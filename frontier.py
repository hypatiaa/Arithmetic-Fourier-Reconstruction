"""Necessary sectors at the 37-sector frontier, using only the Lean row bounds.
No assertion that the budget can actually be attained as rank.
"""
from math import gcd
from collections import defaultdict
import json

N = 720720
factors = (2, 3, 5, 7, 11, 13)
def phi(q):
    n = q
    for p in factors:
        if q % p == 0:
            n = n // p * (p - 1)
    return n

def tag(q):
    r = q // gcd(q, 36)
    return r * (2 if r % 4 == 0 else 4 if r % 2 == 0 else 1)

def cost(q):
    return phi(q) if q % 8 else 3 * phi(q) // 4

sectors = [q for q in range(1,N+1) if N % q == 0 and q % 144]
def best(count, banned=()):
    # Exchange within each class first. The remaining slots are unrestricted.
    groups = defaultdict(list)
    for q in sectors:
        if q not in banned:
            groups[tag(q)].append(q)
    assert len(groups)==32
    picked = {max(g, key=cost) for g in groups.values()}
    extra = sorted(set(sectors)-set(banned)-picked, key=lambda q:(-cost(q),q))
    picked.update(extra[:count-32])
    return sum(map(cost,picked)),sorted(picked)

if __name__ == '__main__':
    assert best(36)[0]==236550 and len(sectors)==224
    upper, example = best(37)
    required = {q:best(37,[q])[0] for q in example if best(37,[q])[0] < N//3}
    assert all(best(37,[q])[0] == upper for q in set(sectors)-set(example))
    print(json.dumps(dict(budget_36=best(36)[0], budget_37=upper,
        required_at_37_with_best_budget_if_absent=required,
        one_max_cost_selection_only=example),indent=2))
