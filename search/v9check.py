import sys, itertools
sys.path.insert(0, r'C:\Users\Lenovo\Desktop\one_project\search')
import nonabelian_scan as ns
import networkx as nx
R = nx.convert_node_labels_to_integers(nx.cartesian_product(nx.complete_graph(3), nx.complete_graph(3)))
G = nx.complement(R)
print('SRG(9,4,1,2) rook graph; complement: gamma=%d alpha=%d theta=%d'
      % (ns.gamma_exact(G), ns.alpha_exact(G), ns.theta_exact(G)))
print('theta > gamma:', ns.theta_exact(G) > ns.gamma_exact(G))
