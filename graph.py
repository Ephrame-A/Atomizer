from collections import deque
from pantograph.expr import Goal

def order_by_successors(goals: list[Goal]) -> list[Goal]:
    """
    Order goals so that successors come before predecessors.

    A goal ?h is a successor of ?g if ?g's target or context mentions ?h.
    We solve successors first because their solutions may instantiate
    coupled metavariables, automatically solving predecessors.
    """
    if len(goals) <= 1:
        return goals

    n = len(goals)
    in_degree = [0] * n
    dependents = [[] for _ in range(n)]

    for i, g in enumerate(goals):
        if g.sibling_dep:
            for j in g.sibling_dep:
                if 0 <= j < n:
                    dependents[j].append(i)
                    in_degree[i] += 1

    queue = deque()
    for i in range(n):
        if in_degree[i] == 0:
            queue.append(i)

    ordered_indices = []
    while queue:
        idx = queue.popleft()
        ordered_indices.append(idx)
        for dep_idx in dependents[idx]:
            in_degree[dep_idx] -= 1
            if in_degree[dep_idx] == 0:
                queue.append(dep_idx)

    # Backup for cyclic dependencies
    for i in range(n):
        if i not in ordered_indices:
            ordered_indices.append(i)

    return [goals[i] for i in ordered_indices]
