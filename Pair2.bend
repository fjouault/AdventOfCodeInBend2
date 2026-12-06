import Base

def Pair2(A: Data, B: Data) -> Data:
  Sigma<&2, &2, A, x => B>

def snd(
  -A: Data,
  -B: Data,
  x: Pair2(A, B)
) -> B:
  match x:
    case Tuple{fst, snd}:
      snd

def fst(
  -A: Data,
  -B: Data,
  x: Pair2(A, B)
) -> A:
  match x:
    case Tuple{fst, snd}:
      fst
