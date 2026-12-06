"""Pass 3: for the graphs left undetermined by pass 2, lower bounds from alpha(G^{x3})^{1/3} (strong cube, 343 vertices).
For k from floor(LB^3)+1 up to floor(theta^3), decide 'independent set of size >= k in G^{x3}' with pysat (Glucose 4,
sequential-counter cardinality), time budget per k; stops at the first UNSAT or timeout.  Reports the best certified
alpha(G^3) lower bound (SAT witness, re-verified) and any UNSAT upper bound found."""
import sys, itertools, threading, networkx as nx, numpy as np
from pysat.formula import CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from small_graph_census_pass2 import bounds
from small_graph_census import theta
BUDGET = float(sys.argv[1]) if len(sys.argv) > 1 else 120.0
UND = ['FhCKG', 'Fh_gg', 'FhEK_', 'FlO[O', 'FlgGg', 'FhcYG', 'FhUk_', 'FzM]W']
for g6 in UND:
    G = nx.from_graph6_bytes(g6.encode()); lb, ub = bounds(G)
    H = nx.convert_node_labels_to_integers(nx.strong_product(nx.strong_product(G, G), G)); N = H.number_of_nodes()
    base = [[-(u+1), -(v+1)] for u, v in H.edges()]
    best, unsat = None, None
    for k in range(int(np.floor(lb**3 + 1e-9)) + 1, int(np.floor(ub**3 + 1e-9)) + 1):
        card = CardEnc.atleast(lits=list(range(1, N+1)), bound=k, top_id=N, encoding=EncType.seqcounter)
        s = Solver(name='glucose4', bootstrap_with=base + card.clauses)
        timer = threading.Timer(BUDGET, s.interrupt); timer.start()
        res = s.solve_limited(expect_interrupt=True); timer.cancel()
        if res is True:
            I = [v for v in range(N) if s.get_model()[v] > 0]
            assert len(I) >= k and not any(H.has_edge(u, v) for u, v in itertools.combinations(I, 2))
            best = k; s.delete(); continue
        if res is False: unsat = k
        s.delete(); break
    msg = f"{g6}: pass-2 bounds [{lb:.6f}, {ub:.6f}] (theta^3 = {ub**3:.3f});"
    if best: msg += f" alpha(G^3) >= {best} -> Theta >= {best**(1/3):.6f}"
    else: msg += " no improvement from the cube"
    if unsat: msg += f"; alpha(G^3) < {unsat} (UNSAT)"
    else: msg += "; next size timed out" if best else ""
    print(msg, flush=True)
