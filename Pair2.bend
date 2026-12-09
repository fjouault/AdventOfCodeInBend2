import Base

def Pair2(-A: Data, -B: Data) -> Data:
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

def show(
  -A: Data,
  -B: Data,
  A.show: A->String,
  B.show: B->String,
  p: Pair2(A,B),
)->String:
  match p:
    case Tuple{fst, snd}:
      A.show(fst) ++ ": " ++ B.show(snd)

def map_snd(
  ~A: Data,
  ~B: Data,
  ~C: Data,
  ~f: B->C,
  self: Pair2(A,B)
)->Pair2(A,C):
  match self:
    case Tuple{fst, snd}:
      Tuple{fst, f(snd)}