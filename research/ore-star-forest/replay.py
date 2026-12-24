from itertools import permutations

n = 9
G = [(0,1),(0,2),(0,3),(4,5),(4,6),(4,7)]
H = [(0,1),(1,2),(2,3)]

def stats(graph):
    degree=[sum(v in edge for edge in graph) for v in range(n)]
    ore=max((degree[u]+degree[v] for u,v in graph),default=2)
    return degree,ore

g,theta_g=stats(G)
h,theta_h=stats(H)
assert sum(x>1 for x in g)==sum(x>1 for x in h)==2
assert theta_g*theta_h==16<2*n
assert theta_g*max(h)+theta_h*max(g)==20>=2*n
for p in permutations(range(n)):
    if all(tuple(sorted((p[u],p[v]))) not in H for u,v in G):
        print(f"theta={theta_g},{theta_h}; centers={sum(x>1 for x in g)},{sum(x>1 for x in h)}; bijection={p}")
        break
else:
    raise AssertionError("no packing")
