import sys
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G, E, imp_P
import disc_local as D
ALL = imp_P(lambda a, b: True)       # Karpenkova matrica parnih brojeva: tautologije za svaki parni n
for n in (6, 10, 12, 14):
    D.check(n, ALL, "sve", 3000)
D.check(16, G, "G", 1500)
