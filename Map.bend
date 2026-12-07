import Base

def get2(
  -A: Data,
  x: Map<&2, A>,
  d: A,
  key: String
) -> A:
  Pair.snd(Map<&2, A>, A, Map.get(A, d, x, key))

def has2(
  -A:Data
  x: Map<&2,A>
  key: String
)->Bool:
  Pair.snd(Map<&2, A>, Bool, Map.has(&2,A, x, key))
