import Base
import ./Explorer.bend as Explorer
import ./Set.bend as Set
import ./lib.bend as L
import ./ExplorerLaws.bend as ExplorerLaws
import ./List.bend as List
import ./Pair2.bend as Pair2

def Le(a: Nat, b: Nat) -> Data:
  match a:
    case 0n:
      Unit
    case 1n+p:
      match b:
        case 0n:
          Empty
        case 1n+q:
          Le(p, q)

# --- the proof of shortestPath -------------------------------------------

type Both<-X: Data, -Y: Data> is Data:
  Both{fst: X, snd: Y}

# membership, as Data
def InD(-T: Data, -x: T, xs: +List<T>) -> Data:
  match xs:
    case []:
      Empty
    case h <> t:
      Either<&2, &2, {x == h : T}, InD(T, x, t)>

# (c, a) is still to be expanded: c is among the configs C still to come, or
# c is the config h being expanded and a among its actions still to come
def Pend(
  -A: Data, -c: String, -a: A, C: +List<String>, -h: String, acts: +List<A>
) -> Data:
  Either<&2, &2, InD(String, c, C), Both<{c == h : String}, InD(A, a, acts)>>

# the state of a node c of the path, whose next action is a, under the
# visited set V and the frontier F
def NodeOK(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -V: Set, -F: Set, -C: +List<String>, -h: String, -acts: +List<A>,
  -c: String, -a: A
) -> Data:
  Either<&2, &2, {False{} == Set.has2(V, c) : Bool},
  Either<&2, &2, Pend(A, c, a, C, h, acts),
  Either<&2, &2, {True{} == Set.has2(F, c) : Bool},
  {True{} == Set.has2(V, Explorer.STR.exec(S,String,A,str,s,c,a)) : Bool}>>>

# every node of the path from c along q
def PI(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -V: Set, -F: Set, -C: +List<String>, -h: String, -acts: +List<A>,
  -c: String, q: +List<A>
) -> Data:
  match q:
    case []:
      {False{} == Set.has2(V, c) : Bool}
    case a <> t:
      Both<InD(A, a, Explorer.STR.actions(S,String,A,str,s,c)),
      Both<NodeOK(S, A, str, s, V, F, C, h, acts, c, a),
      PI(S, A, str, s, V, F, C, h, acts, Explorer.STR.exec(S,String,A,str,s,c,a), t)>>

# some node of the path from c (at position j) along q is pending at depth d
def Wit(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -F: Set, -C: +List<String>, -h: String, -acts: +List<A>,
  -d: Nat, -c: String, q: +List<A>, -j: Nat
) -> Data:
  match q:
    case []:
      Empty
    case a <> t:
      Either<&2, &2,
        Both<InD(A, a, Explorer.STR.actions(S,String,A,str,s,c)),
          Either<&2, &2, Both<Pend(A, c, a, C, h, acts), Le(d, 1n+j)>,
            Both<{True{} == Set.has2(F, c) : Bool}, Le(d, j)>>>,
        Wit(S, A, str, s, F, C, h, acts, d, Explorer.STR.exec(S,String,A,str,s,c,a), t, 1n+j)>

def BoolDisc(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def tf_absurd(-T: Type, x: {True{} == False{} : Bool}) -> T:
  e : Empty = %x : BoolDisc(_)
    Unit{}
  Empty.absurd(T, e)

def le_refl(n: Nat) -> Le(n, n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      le_refl(p)

def le_succ_l(a: Nat, b: Nat, h: Le(1n+a, b)) -> Le(a, b):
  match a:
    case 0n:
      Unit{}
    case 1n+p:
      match b:
        case 0n:
          match h:
        case 1n+q:
          le_succ_l(p, q, h)

def le_succ_r(a: Nat, b: Nat, h: Le(a, b)) -> Le(a, 1n+b):
  match a:
    case 0n:
      Unit{}
    case 1n+p:
      match b:
        case 0n:
          match h:
        case 1n+q:
          le_succ_r(p, q, h)

def le_trans(a: Nat, b: Nat, c: Nat, h1: Le(a, b), h2: Le(b, c)) -> Le(a, c):
  match a:
    case 0n:
      Unit{}
    case 1n+p:
      match b:
        case 0n:
          match h1:
        case 1n+q:
          match c:
            case 0n:
              match h2:
            case 1n+r:
              le_trans(p, q, r, h1, h2)

def endpos(-A: Data, q: List<&2, A>, j: Nat) -> Nat:
  match q:
    case []:
      j
    case a <> t:
      endpos(A, t, 1n+j)

def le_endpos(-A: Data, q: List<&2, A>, +j: Nat) -> Le(j, endpos(A, q, j)):
  match q:
    case []:
      le_refl(j)
    case a <> +t:
      le_succ_l(j, endpos(A, t, 1n+j), le_endpos(A, t, 1n+j))

def endpos_succ(-A: Data, q: List<&2, A>, j: Nat) ->
  {endpos(A, q, 1n+j) == 1n+endpos(A, q, j) : Nat}:
  match q:
    case []:
      {==}
    case a <> t:
      endpos_succ(A, t, 1n+j)

def endpos_len(-A: Data, q: List<&2, A>) ->
  {List.length(&2, A, q) == endpos(A, q, 0n) : Nat}:
  match q:
    case []:
      {==}
    case a <> +t:
      %Equal.sym(Nat, endpos(A, t, 1n), 1n+endpos(A, t, 0n), endpos_succ(A, t, 0n)) : {1n+List.length(&2, A, t) == _ : Nat}
      %endpos_len(A, t) : {1n+List.length(&2, A, t) == 1n+_ : Nat}
      {==}

def lt_le_absurd(n: Nat, m: Nat, h: Le(m, n), p: {True{} == Cmp.is_lt(Nat.cmp(n, m)) : Bool}) -> Empty:
  match n:
    case 0n:
      match m:
        case 0n:
          tf_absurd(Empty, p)
        case 1n+mp:
          match h:
    case 1n+np:
      match m:
        case 0n:
          tf_absurd(Empty, p)
        case 1n+mp:
          lt_le_absurd(np, mp, h, p)

def hd(-T: Data, d: T, xs: List<&2, T>) -> T:
  match xs:
    case []:
      d
    case h <> t:
      h

def in_to_ind(-T: Data, -x: T, xs: List<&2, T>, m: List.in(T, x, xs)) -> InD(T, x, xs):
  match xs:
    case []:
      match m:
    case h <> t:
      match m:
        case Inl{e}:
          Inl{Equal.cong(List<&2, T>, T, l => hd(T, x, l), x <> t, h <> t, e)}
        case Inr{r}:
          Inr{in_to_ind(T, x, t, r)}

def pi0(
  ~S: Data, ~A: Data, ~str: Explorer.STR<S,String,A>,
  +s: S, -C: +List<String>, -h: String, -acts: +List<A>, q: List<&2, A>, +c: String,
  v: ExplorerLaws.Valid(S, A, str, s, c, q)
) -> PI(S, A, str, s, Set.new, Set.new, C, h, acts, c, q):
  match q:
    case []:
      {==}
    case +a <> t:
      (m, vr) = v
      Both{
        in_to_ind(A, a, Explorer.STR.actions(S,String,A,str,s,c), m),
        Both{
          Inl{{==}},
          pi0(~S, ~A, ~str, s, C, h, acts, t, Explorer.STR.exec(S,String,A,str,s,c,a), vr)}}

# the search state: accepted at a depth within L, or else PI and Wit hold
def St(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  explo: Explorer.Explo, -C: +List<String>, -h: String, -acts: +List<A>,
  -d: Nat, -c: String, +q: +List<A>
) -> Data:
  match explo:
    case Explorer.Explo{F, V, acc, dd}:
      match acc:
        case True{}:
          Le(dd, endpos(A, q, 0n))
        case False{}:
          Both<PI(S, A, str, s, V, F, C, h, acts, c, q),
            Wit(S, A, str, s, F, C, h, acts, d, c, q, 0n)>

# the final result: accepted at a depth within L, or not accepted
def Res(explo: Explorer.Explo, L: Nat) -> Data:
  match explo:
    case Explorer.Explo{F, V, acc, dd}:
      match acc:
        case True{}:
          Le(dd, L)
        case False{}:
          Unit

# the search state paired with the guide's result r
def St2(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  explo: Explorer.Explo, r: Explorer.Explo, -C: +List<String>, -h: String, -acts: +List<A>,
  -d: Nat, -c: String, +q: +List<A>
) -> Data:
  Both<St(S, A, str, s, explo, C, h, acts, d, c, q), Res(r, endpos(A, q, 0n))>

def StP(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  p: Sigma<&2, &2, Explorer.Explo, x => Explorer.Explo>, -C: +List<String>, -h: String, -acts: +List<A>,
  -d: Nat, -c: String, +q: +List<A>
) -> Data:
  match p:
    case Tuple{e, r}:
      St2(S, A, str, s, e, r, C, h, acts, d, c, q)

def stp_split(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  p: Sigma<&2, &2, Explorer.Explo, x => Explorer.Explo>, -C: +List<String>, -h: String, -acts: +List<A>,
  -d: Nat, -c: String, +q: +List<A>,
  sp: StP(S, A, str, s, p, C, h, acts, d, c, q)
) -> St2(S, A, str, s, Pair2.fst(Explorer.Explo, Explorer.Explo, p), Pair2.snd(Explorer.Explo, Explorer.Explo, p), C, h, acts, d, c, q):
  match p:
    case Tuple{e, r}:
      sp

def bcase(
  -P: Bool -> Type, b: Bool,
  t: {True{} == b : Bool} -> P(True{}),
  f: {False{} == b : Bool} -> P(False{})
) -> P(b):
  match b:
    case True{}:
      t({==})
    case False{}:
      f({==})

def clash(-T: Type, -b: Bool, e1: {True{} == b : Bool}, e2: {False{} == b : Bool}) -> T:
  tf_absurd(T, Equal.trans(Bool, True{}, b, False{}, e1, Equal.sym(Bool, False{}, b, e2)))

def wit_le(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -F: Set, -C: +List<String>, -h: String, -acts: +List<A>,
  +d: Nat, q: +List<A>, -c: String, +j: Nat,
  w: Wit(S, A, str, s, F, C, h, acts, d, c, q, j)
) -> Le(d, endpos(A, q, j)):
  match q:
    case []:
      match w:
    case a <> +t:
      match w:
        case Inl{x}:
          match x:
            case Both{_, o}:
              match o:
                case Inl{p}:
                  match p:
                    case Both{_, le}:
                      le_trans(d, 1n+j, endpos(A, t, 1n+j), le, le_endpos(A, t, 1n+j))
                case Inr{p}:
                  match p:
                    case Both{_, le}:
                      le_trans(d, 1n+j, endpos(A, t, 1n+j), le_succ_r(d, j, le), le_endpos(A, t, 1n+j))
        case Inr{r}:
          wit_le(S, A, str, s, F, C, h, acts, d, t, Explorer.STR.exec(S,String,A,str,s,c,a), 1n+j, r)

# from a visited node of the path, walk forward to a pending one
def walk(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -V: Set, -F: Set, -C: +List<String>, -h: String, -acts: +List<A>,
  +d: Nat, q: +List<A>, -c: String, +k: Nat,
  pi: PI(S, A, str, s, V, F, C, h, acts, c, q),
  vis: {True{} == Set.has2(V, c) : Bool},
  le: Le(d, k)
) -> Wit(S, A, str, s, F, C, h, acts, d, c, q, k):
  match q:
    case []:
      clash(Empty, Set.has2(V, c), vis, pi)
    case a <> t:
      match pi:
        case Both{ind, rest}:
          match rest:
            case Both{nok, pt}:
              match nok:
                case Inl{nv}:
                  clash(Wit(S, A, str, s, F, C, h, acts, d, c, a <> t, k), Set.has2(V, c), vis, nv)
                case Inr{n1}:
                  match n1:
                    case Inl{pend}:
                      Inl{Both{ind, Inl{Both{pend, le_succ_r(d, k, le)}}}}
                    case Inr{n2}:
                      match n2:
                        case Inl{inF}:
                          Inl{Both{ind, Inr{Both{inF, le}}}}
                        case Inr{sv}:
                          Inr{walk(S, A, str, s, V, F, C, h, acts, d, t, Explorer.STR.exec(S,String,A,str,s,c,a), 1n+k, pt, sv, le_succ_r(d, k, le))}

def succ_rw(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -V: Set, -c: String, -h: String, -a: A, -b: A,
  ch: {c == h : String}, ab: {a == b : A},
  vx: {True{} == Set.has2(V, Explorer.STR.exec(S,String,A,str,s,h,b)) : Bool}
) -> {True{} == Set.has2(V, Explorer.STR.exec(S,String,A,str,s,c,a)) : Bool}:
  %Equal.sym(String, c, h, ch) : {True{} == Set.has2(V, Explorer.STR.exec(S,String,A,str,s,_,a)) : Bool}
  %Equal.sym(A, a, b, ab) : {True{} == Set.has2(V, Explorer.STR.exec(S,String,A,str,s,h,_)) : Bool}
  vx

def nok_keep(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -V: Set, -F: Set, -C: +List<String>, -h: String, -b: A, -t: +List<A>,
  -c: String, -a: A,
  nok: NodeOK(S, A, str, s, V, F, C, h, b <> t, c, a),
  vx: {True{} == Set.has2(V, Explorer.STR.exec(S,String,A,str,s,h,b)) : Bool}
) -> NodeOK(S, A, str, s, V, F, C, h, t, c, a):
  match nok:
    case Inl{nv}:
      Inl{nv}
    case Inr{n1}:
      match n1:
        case Inl{pend}:
          match pend:
            case Inl{ic}:
              Inr{Inl{Inl{ic}}}
            case Inr{p}:
              match p:
                case Both{ch, ia}:
                  match ia:
                    case Inl{ab}:
                      Inr{Inr{Inr{succ_rw(S, A, str, s, V, c, h, a, b, ch, ab, vx)}}}
                    case Inr{it}:
                      Inr{Inl{Inr{Both{ch, it}}}}
        case Inr{n2}:
          Inr{Inr{n2}}

def pi_keep(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -V: Set, -F: Set, -C: +List<String>, -h: String, -b: A, -t: +List<A>,
  q: +List<A>, -c: String,
  pi: PI(S, A, str, s, V, F, C, h, b <> t, c, q),
  +vx: {True{} == Set.has2(V, Explorer.STR.exec(S,String,A,str,s,h,b)) : Bool}
) -> PI(S, A, str, s, V, F, C, h, t, c, q):
  match q:
    case []:
      pi
    case a <> r:
      match pi:
        case Both{ind, rest}:
          match rest:
            case Both{nok, pt}:
              Both{ind, Both{
                nok_keep(S, A, str, s, V, F, C, h, b, t, c, a, nok, vx),
                pi_keep(S, A, str, s, V, F, C, h, b, t, r, Explorer.STR.exec(S,String,A,str,s,c,a), pt, vx)}}

def add_has(
  ~setHasAdd: @-st: Set -> @-x: String ->
    {True{} == Set.has2(Set.add(st, x), x) : Bool},
  -F: Set, -x: String, -c: String, cx: {c == x : String}
) -> {True{} == Set.has2(Set.add(F, x), c) : Bool}:
  %Equal.sym(String, c, x, cx) : {True{} == Set.has2(Set.add(F, x), _) : Bool}
  setHasAdd(F, x)

def nok_new(
  ~setHasAdd: @-st: Set -> @-x: String ->
    {True{} == Set.has2(Set.add(st, x), x) : Bool},
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -V: Set, -F: Set, -C: +List<String>, -h: String, -t: +List<A>,
  -c: String, -a: A, -x: String,
  sd: {c == x : String} | {True{} == Set.has2(V, c) : Bool},
  nv: {False{} == Set.has2(V, c) : Bool}
) -> NodeOK(S, A, str, s, Set.add(V, x), Set.add(F, x), C, h, t, c, a):
  match sd:
    case Inl{cx}:
      Inr{Inr{Inl{add_has(~setHasAdd, F, x, c, cx)}}}
    case Inr{vc}:
      clash(NodeOK(S, A, str, s, Set.add(V, x), Set.add(F, x), C, h, t, c, a), Set.has2(V, c), vc, nv)

def nok_add(
  ~setHasAdd: @-st: Set -> @-x: String ->
    {True{} == Set.has2(Set.add(st, x), x) : Bool},
  ~setAddSound: @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool} ->
    ({y == x : String} | {True{} == Set.has2(st, y) : Bool}),
  ~setAddMono: @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool},
  ~S: Data, ~A: Data, ~str: Explorer.STR<S,String,A>,
  +s: S, +V: Set, +F: Set, -C: +List<String>, +h: String, +b: A, -t: +List<A>,
  +c: String, -a: A,
  nok: NodeOK(S, A, str, s, V, F, C, h, b <> t, c, a)
) -> NodeOK(S, A, str, s,
    Set.add(V, Explorer.STR.exec(S,String,A,str,s,h,b)),
    Set.add(F, Explorer.STR.exec(S,String,A,str,s,h,b)), C, h, t, c, a):
  match nok:
    case Inl{nv}:
      bcase(
        _ => NodeOK(S, A, str, s,
          Set.add(V, Explorer.STR.exec(S,String,A,str,s,h,b)),
          Set.add(F, Explorer.STR.exec(S,String,A,str,s,h,b)), C, h, t, c, a),
        Set.has2(Set.add(V, Explorer.STR.exec(S,String,A,str,s,h,b)), c),
        e => nok_new(~setHasAdd, S, A, str, s, V, F, C, h, t, c, a,
          Explorer.STR.exec(S,String,A,str,s,h,b),
          setAddSound(V, Explorer.STR.exec(S,String,A,str,s,h,b), c, e), nv),
        e => Inl{e})
    case Inr{n1}:
      match n1:
        case Inl{pend}:
          match pend:
            case Inl{ic}:
              Inr{Inl{Inl{ic}}}
            case Inr{p}:
              match p:
                case Both{ch, ia}:
                  match ia:
                    case Inl{ab}:
                      Inr{Inr{Inr{succ_rw(S, A, str, s,
                        Set.add(V, Explorer.STR.exec(S,String,A,str,s,h,b)), c, h, a, b, ch, ab,
                        setHasAdd(V, Explorer.STR.exec(S,String,A,str,s,h,b)))}}}
                    case Inr{it}:
                      Inr{Inl{Inr{Both{ch, it}}}}
        case Inr{n2}:
          match n2:
            case Inl{inF}:
              Inr{Inr{Inl{setAddMono(F, Explorer.STR.exec(S,String,A,str,s,h,b), c, inF)}}}
            case Inr{sv}:
              Inr{Inr{Inr{setAddMono(V, Explorer.STR.exec(S,String,A,str,s,h,b), Explorer.STR.exec(S,String,A,str,s,c,a), sv)}}}

def not_end(
  -S: Data, -accept: S -> String -> Bool, -s: S,
  -V: Set, -c: String, -x: String,
  sd: {c == x : String} | {True{} == Set.has2(V, c) : Bool},
  nv: {False{} == Set.has2(V, c) : Bool},
  ax: {False{} == accept(s, x) : Bool},
  ae: {True{} == accept(s, c) : Bool}
) -> Empty:
  match sd:
    case Inl{cx}:
      clash(Empty, accept(s, x),
        Equal.trans(Bool, True{}, accept(s, c), accept(s, x), ae,
          Equal.cong(String, Bool, cc => accept(s, cc), c, x, cx)),
        ax)
    case Inr{vc}:
      clash(Empty, Set.has2(V, c), vc, nv)

def pi_add(
  ~setHasAdd: @-st: Set -> @-x: String ->
    {True{} == Set.has2(Set.add(st, x), x) : Bool},
  ~setAddSound: @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool} ->
    ({y == x : String} | {True{} == Set.has2(st, y) : Bool}),
  ~setAddMono: @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool},
  ~S: Data, ~A: Data, ~str: Explorer.STR<S,String,A>, ~accept: S -> String -> Bool,
  +s: S, +V: Set, +F: Set, -C: +List<String>, +h: String, +b: A, -t: +List<A>,
  q: +List<A>, +c: String,
  +pi: PI(S, A, str, s, V, F, C, h, b <> t, c, q),
  +ax: {False{} == accept(s, Explorer.STR.exec(S,String,A,str,s,h,b)) : Bool},
  +ae: {True{} == accept(s, Explorer.replay.go(S, A, str, q, c, s)) : Bool}
) -> PI(S, A, str, s,
    Set.add(V, Explorer.STR.exec(S,String,A,str,s,h,b)),
    Set.add(F, Explorer.STR.exec(S,String,A,str,s,h,b)), C, h, t, c, q):
  match q:
    case []:
      bcase(
        bb => {False{} == bb : Bool},
        Set.has2(Set.add(V, Explorer.STR.exec(S,String,A,str,s,h,b)), c),
        e => Empty.absurd({False{} == True{} : Bool},
          not_end(S, accept, s, V, c, Explorer.STR.exec(S,String,A,str,s,h,b),
            setAddSound(V, Explorer.STR.exec(S,String,A,str,s,h,b), c, e), pi, ax, ae)),
        e => {==})
    case +a <> r:
      match pi:
        case Both{ind, rest}:
          match rest:
            case Both{nok, pt}:
              Both{ind, Both{
                nok_add(~setHasAdd, ~setAddSound, ~setAddMono, ~S, ~A, ~str,
                  s, V, F, C, h, b, t, c, a, nok),
                pi_add(~setHasAdd, ~setAddSound, ~setAddMono, ~S, ~A, ~str, ~accept,
                  s, V, F, C, h, b, t, r, Explorer.STR.exec(S,String,A,str,s,c,a), pt, ax, ae)}}

def FS(ad: Bool, +F: Set, x: String) -> Set:
  Bool.pick(Set, ad, Set.add(F, x), F)

def mono_ad(
  ~setAddMono: @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool},
  ad: Bool, -F: Set, -x: String, -y: String,
  e: {True{} == Set.has2(F, y) : Bool}
) -> {True{} == Set.has2(FS(ad, F, x), y) : Bool}:
  match ad:
    case True{}:
      setAddMono(F, x, y, e)
    case False{}:
      e

def wit_step(
  ~setAddMono: @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool},
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  ad: Bool, -V2: Set, -F: Set, -C: +List<String>, -h: String, -b: A, -t: +List<A>,
  +d: Nat, q: +List<A>, -c: String, +j: Nat,
  w: Wit(S, A, str, s, F, C, h, b <> t, d, c, q, j),
  pi2: PI(S, A, str, s, V2, FS(ad, F, Explorer.STR.exec(S,String,A,str,s,h,b)), C, h, t, c, q),
  vx: {True{} == Set.has2(V2, Explorer.STR.exec(S,String,A,str,s,h,b)) : Bool}
) -> Wit(S, A, str, s, FS(ad, F, Explorer.STR.exec(S,String,A,str,s,h,b)), C, h, t, d, c, q, j):
  match q:
    case []:
      match w:
    case a <> r:
      match w:
        case Inl{x}:
          match x:
            case Both{ind, o}:
              match o:
                case Inl{p}:
                  match p:
                    case Both{pend, le}:
                      match pend:
                        case Inl{ic}:
                          Inl{Both{ind, Inl{Both{Inl{ic}, le}}}}
                        case Inr{p2}:
                          match p2:
                            case Both{ch, ia}:
                              match ia:
                                case Inl{ab}:
                                  match pi2:
                                    case Both{_, rest}:
                                      match rest:
                                        case Both{_, pt}:
                                          Inr{walk(S, A, str, s, V2,
                                            FS(ad, F, Explorer.STR.exec(S,String,A,str,s,h,b)),
                                            C, h, t, d, r, Explorer.STR.exec(S,String,A,str,s,c,a), 1n+j,
                                            pt, succ_rw(S, A, str, s, V2, c, h, a, b, ch, ab, vx), le)}
                                case Inr{it}:
                                  Inl{Both{ind, Inl{Both{Inr{Both{ch, it}}, le}}}}
                case Inr{p}:
                  match p:
                    case Both{inF, le}:
                      Inl{Both{ind, Inr{Both{
                        mono_ad(~setAddMono, ad, F, Explorer.STR.exec(S,String,A,str,s,h,b), c, inF),
                        le}}}}
        case Inr{wr}:
          match pi2:
            case Both{_, rest}:
              match rest:
                case Both{_, pt}:
                  Inr{wit_step(~setAddMono, S, A, str, s, ad, V2, F, C, h, b, t, d, r,
                    Explorer.STR.exec(S,String,A,str,s,c,a), 1n+j, wr, pt, vx)}

def pend_pop(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -hh: String, -tt: +List<String>, -h0: String, -c: String, -a: A,
  ind: InD(A, a, Explorer.STR.actions(S,String,A,str,s,c)),
  pend: Pend(A, c, a, hh <> tt, h0, [])
) -> Pend(A, c, a, tt, hh, Explorer.STR.actions(S,String,A,str,s,hh)):
  match pend:
    case Inl{ic}:
      match ic:
        case Inl{+ch}:
          %ch : Pend(A, c, a, tt, hh, Explorer.STR.actions(S,String,A,str,s,_))
          Inr{Both{ch, ind}}
        case Inr{it}:
          Inl{it}
    case Inr{p}:
      match p:
        case Both{_, e}:
          match e:

def nok_pop(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -V: Set, -F: Set, -hh: String, -tt: +List<String>, -h0: String, -c: String, -a: A,
  ind: InD(A, a, Explorer.STR.actions(S,String,A,str,s,c)),
  nok: NodeOK(S, A, str, s, V, F, hh <> tt, h0, [], c, a)
) -> NodeOK(S, A, str, s, V, F, tt, hh, Explorer.STR.actions(S,String,A,str,s,hh), c, a):
  match nok:
    case Inl{nv}:
      Inl{nv}
    case Inr{n1}:
      match n1:
        case Inl{pend}:
          Inr{Inl{pend_pop(S, A, str, s, hh, tt, h0, c, a, ind, pend)}}
        case Inr{n2}:
          Inr{Inr{n2}}

def pi_pop(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -V: Set, -F: Set, -hh: String, -tt: +List<String>, -h0: String,
  q: +List<A>, -c: String,
  pi: PI(S, A, str, s, V, F, hh <> tt, h0, [], c, q)
) -> PI(S, A, str, s, V, F, tt, hh, Explorer.STR.actions(S,String,A,str,s,hh), c, q):
  match q:
    case []:
      pi
    case a <> r:
      match pi:
        case Both{+ind, rest}:
          match rest:
            case Both{nok, pt}:
              Both{ind, Both{
                nok_pop(S, A, str, s, V, F, hh, tt, h0, c, a, ind, nok),
                pi_pop(S, A, str, s, V, F, hh, tt, h0, r, Explorer.STR.exec(S,String,A,str,s,c,a), pt)}}

def wit_pop(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -F: Set, -hh: String, -tt: +List<String>, -h0: String, -d: Nat,
  q: +List<A>, -c: String, -j: Nat,
  w: Wit(S, A, str, s, F, hh <> tt, h0, [], d, c, q, j)
) -> Wit(S, A, str, s, F, tt, hh, Explorer.STR.actions(S,String,A,str,s,hh), d, c, q, j):
  match q:
    case []:
      match w:
    case a <> r:
      match w:
        case Inl{x}:
          match x:
            case Both{+ind, o}:
              match o:
                case Inl{p}:
                  match p:
                    case Both{pend, le}:
                      Inl{Both{ind, Inl{Both{pend_pop(S, A, str, s, hh, tt, h0, c, a, ind, pend), le}}}}
                case Inr{p}:
                  Inl{Both{ind, Inr{p}}}
        case Inr{wr}:
          Inr{wit_pop(S, A, str, s, F, hh, tt, h0, d, r, Explorer.STR.exec(S,String,A,str,s,c,a), 1n+j, wr)}

def nok_layer(
  ~setToList: @-st: Set -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    List.in(String, y, Set.to_list(st)),
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -V: Set, +F: Set, -h0: String, -c: String, -a: A,
  nok: NodeOK(S, A, str, s, V, F, [], h0, [], c, a)
) -> NodeOK(S, A, str, s, V, Set.new, Set.to_list(F), h0, [], c, a):
  match nok:
    case Inl{nv}:
      Inl{nv}
    case Inr{n1}:
      match n1:
        case Inl{pend}:
          match pend:
            case Inl{e}:
              match e:
            case Inr{p}:
              match p:
                case Both{_, e}:
                  match e:
        case Inr{n2}:
          match n2:
            case Inl{inF}:
              Inr{Inl{Inl{in_to_ind(String, c, Set.to_list(F), setToList(F, c, inF))}}}
            case Inr{sv}:
              Inr{Inr{Inr{sv}}}

def pi_layer(
  ~setToList: @-st: Set -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    List.in(String, y, Set.to_list(st)),
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  -V: Set, +F: Set, -h0: String, q: +List<A>, -c: String,
  pi: PI(S, A, str, s, V, F, [], h0, [], c, q)
) -> PI(S, A, str, s, V, Set.new, Set.to_list(F), h0, [], c, q):
  match q:
    case []:
      pi
    case a <> r:
      match pi:
        case Both{ind, rest}:
          match rest:
            case Both{nok, pt}:
              Both{ind, Both{
                nok_layer(~setToList, S, A, str, s, V, F, h0, c, a, nok),
                pi_layer(~setToList, S, A, str, s, V, F, h0, r, Explorer.STR.exec(S,String,A,str,s,c,a), pt)}}

def wit_layer(
  ~setToList: @-st: Set -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    List.in(String, y, Set.to_list(st)),
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  +F: Set, -h0: String, -d: Nat, q: +List<A>, -c: String, -j: Nat,
  w: Wit(S, A, str, s, F, [], h0, [], d, c, q, j)
) -> Wit(S, A, str, s, Set.new, Set.to_list(F), h0, [], 1n+d, c, q, j):
  match q:
    case []:
      match w:
    case a <> r:
      match w:
        case Inl{x}:
          match x:
            case Both{ind, o}:
              match o:
                case Inl{p}:
                  match p:
                    case Both{pend, _}:
                      match pend:
                        case Inl{e}:
                          match e:
                        case Inr{p2}:
                          match p2:
                            case Both{_, e}:
                              match e:
                case Inr{p}:
                  match p:
                    case Both{inF, le}:
                      Inl{Both{ind, Inl{Both{
                        Inl{in_to_ind(String, c, Set.to_list(F), setToList(F, c, inF))}, le}}}}
        case Inr{wr}:
          Inr{wit_layer(~setToList, S, A, str, s, F, h0, d, r, Explorer.STR.exec(S,String,A,str,s,c,a), 1n+j, wr)}

# one expansion: explore.go over the actions of h
def eg(
  ~setHasAdd: @-st: Set -> @-x: String ->
    {True{} == Set.has2(Set.add(st, x), x) : Bool},
  ~setAddSound: @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool} ->
    ({y == x : String} | {True{} == Set.has2(st, y) : Bool}),
  ~setAddMono: @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool},
  ~S: Data, ~A: Data, ~str: Explorer.STR<S,String,A>, ~accept: S -> String -> Bool,
  +s: S, acts: +List<A>, +h: String, explo: Explorer.Explo, r: Explorer.Explo, +d: Nat,
  -C: +List<String>, +q: +List<A>, +c: String,
  +ae: {True{} == accept(s, Explorer.replay.go(S, A, str, q, c, s)) : Bool},
  st: St2(S, A, str, s, explo, r, C, h, acts, d, c, q)
) -> StP(S, A, str, s,
    Explorer.explore.go(S, A, Explorer.Explo, str, accept,
      Explorer.Guide{_ => False{}, Explorer.Explo.accepted, explo=>r=>_=>_=>explo}, s, acts, r, h, explo, d),
    C, h, [], d, c, q):
  match acts:
    case []:
      st
    case +b <> +t:
      match explo:
        case Explorer.Explo{+F, +V, acc, dd}:
          match acc:
            case True{}:
              match st:
                case Both{+le, _}:
                  Both{le, le}
            case False{}:
              match st:
                case Both{stb, _}:
                  match stb:
                    case Both{+pi, +wit}:
                      bcase(
                        bb => StP(S, A, str, s,
                          L.If(Sigma<&2, &2, Explorer.Explo, x => Explorer.Explo>, bb,
                            _ => Tuple{Explorer.Explo{F, V, bb, d}, Explorer.Explo{F, V, bb, d}},
                            _ => Explorer.explore.go(S, A, Explorer.Explo, str, accept,
                              Explorer.Guide{_ => False{}, Explorer.Explo.accepted, explo=>r=>_=>_=>explo}, s, t, Explorer.Explo{F, V, bb, d}, h,
                              Explorer.Explo.add(Explorer.Explo{F, V, bb, d}, Explorer.STR.exec(S,String,A,str,s,h,b)), d)),
                          C, h, [], d, c, q),
                        accept(s, Explorer.STR.exec(S,String,A,str,s,h,b)),
                        at => Both{
                          wit_le(S, A, str, s, F, C, h, b <> t, d, q, c, 0n, wit),
                          wit_le(S, A, str, s, F, C, h, b <> t, d, q, c, 0n, wit)},
                        +ea => bcase(
                          vb => StP(S, A, str, s,
                            Explorer.explore.go(S, A, Explorer.Explo, str, accept,
                              Explorer.Guide{_ => False{}, Explorer.Explo.accepted, explo=>r=>_=>_=>explo}, s, t, Explorer.Explo{F, V, False{}, d}, h,
                              L.If(Explorer.Explo, vb,
                                _ => Explorer.Explo{F, V, False{}, d},
                                _ => Explorer.Explo{
                                  Set.add(F, Explorer.STR.exec(S,String,A,str,s,h,b)),
                                  Set.add(V, Explorer.STR.exec(S,String,A,str,s,h,b)), False{}, d}), d),
                            C, h, [], d, c, q),
                          Set.has2(V, Explorer.STR.exec(S,String,A,str,s,h,b)),
                          +vt => eg(~setHasAdd, ~setAddSound, ~setAddMono, ~S, ~A, ~str, ~accept,
                            s, t, h, Explorer.Explo{F, V, False{}, d}, Explorer.Explo{F, V, False{}, d}, d, C, q, c, ae,
                            Both{Both{
                              pi_keep(S, A, str, s, V, F, C, h, b, t, q, c, pi, vt),
                              wit_step(~setAddMono, S, A, str, s, False{}, V, F, C, h, b, t, d, q, c, 0n, wit,
                                pi_keep(S, A, str, s, V, F, C, h, b, t, q, c, pi, vt), vt)}, Unit{}}),
                          vf => eg(~setHasAdd, ~setAddSound, ~setAddMono, ~S, ~A, ~str, ~accept,
                            s, t, h,
                            Explorer.Explo{
                              Set.add(F, Explorer.STR.exec(S,String,A,str,s,h,b)),
                              Set.add(V, Explorer.STR.exec(S,String,A,str,s,h,b)), False{}, d},
                            Explorer.Explo{F, V, False{}, d},
                            d, C, q, c, ae,
                            Both{Both{
                              pi_add(~setHasAdd, ~setAddSound, ~setAddMono, ~S, ~A, ~str, ~accept,
                                s, V, F, C, h, b, t, q, c, pi, ea, ae),
                              wit_step(~setAddMono, S, A, str, s, True{},
                                Set.add(V, Explorer.STR.exec(S,String,A,str,s,h,b)), F, C, h, b, t, d, q, c, 0n, wit,
                                pi_add(~setHasAdd, ~setAddSound, ~setAddMono, ~S, ~A, ~str, ~accept,
                                  s, V, F, C, h, b, t, q, c, pi, ea, ae),
                                setHasAdd(V, Explorer.STR.exec(S,String,A,str,s,h,b)))}, Unit{}})))

def st_res(
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  explo: Explorer.Explo, -C: +List<String>, -h: String, -acts: +List<A>,
  -d: Nat, -c: String, +q: +List<A>,
  st: St(S, A, str, s, explo, C, h, acts, d, c, q)
) -> Res(explo, endpos(A, q, 0n)):
  match explo:
    case Explorer.Explo{F, V, acc, dd}:
      match acc:
        case True{}:
          st
        case False{}:
          Unit{}

def st_layer(
  ~setToList: @-st: Set -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    List.in(String, y, Set.to_list(st)),
  -S: Data, -A: Data, -str: Explorer.STR<S,String,A>, -s: S,
  +F: Set, -V: Set, acc: Bool, -dd: Nat, -h0: String, -d: Nat,
  +q: +List<A>, -c: String,
  st: St(S, A, str, s, Explorer.Explo{F, V, acc, dd}, [], h0, [], d, c, q)
) -> St(S, A, str, s, Explorer.Explo{Set.new, V, acc, dd}, Set.to_list(F), h0, [], 1n+d, c, q):
  match acc:
    case True{}:
      st
    case False{}:
      match st:
        case Both{pi, wit}:
          Both{
            pi_layer(~setToList, S, A, str, s, V, F, h0, q, c, pi),
            wit_layer(~setToList, S, A, str, s, F, h0, d, q, c, 0n, wit)}

# the whole search: explore2
def ex2(
  ~setHasAdd: @-st: Set -> @-x: String ->
    {True{} == Set.has2(Set.add(st, x), x) : Bool},
  ~setAddSound: @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool} ->
    ({y == x : String} | {True{} == Set.has2(st, y) : Bool}),
  ~setAddMono: @-st: Set -> @-x: String -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    {True{} == Set.has2(Set.add(st, x), y) : Bool},
  ~setToList: @-st: Set -> @-y: String ->
    {True{} == Set.has2(st, y) : Bool} ->
    List.in(String, y, Set.to_list(st)),
  ~S: Data, ~A: Data, ~str: Explorer.STR<S,String,A>, ~accept: S -> String -> Bool,
  +s: S, fuel: Nat, +d: Nat, configs: +List<String>, explo: Explorer.Explo, +r: Explorer.Explo, +h0: String,
  +q: +List<A>, +c: String,
  +ae: {True{} == accept(s, Explorer.replay.go(S, A, str, q, c, s)) : Bool},
  st: St2(S, A, str, s, explo, r, configs, h0, [], d, c, q)
) -> Res(Explorer.explore2(S, A, Explorer.Explo, str, accept,
      Explorer.Guide{_ => False{}, Explorer.Explo.accepted, explo=>r=>depth=>config=>explo}, s, fuel, d, configs, r, explo),
    endpos(A, q, 0n)):
  match fuel:
    case 0n:
      match st:
        case Both{_, rr}:
          rr
    case 1n+fp:
      match configs:
        case []:
          match explo:
            case Explorer.Explo{+F, +V, +acc, +dd}:
              match st:
                case Both{+stb, +rr}:
                  bcase(
                    bb => Res(L.If(Explorer.Explo, bb,
                      _ => r,
                      _ => Explorer.explore2(S, A, Explorer.Explo, str, accept,
                        Explorer.Guide{_ => False{}, Explorer.Explo.accepted, explo=>r=>_=>_=>explo}, s, fp, 1n+d,
                        Set.to_list(F), r, Explorer.Explo{Set.new, V, acc, dd})),
                      endpos(A, q, 0n)),
                    Bool.or(Set.is_empty(F), acc),
                    _ => rr,
                    _ => ex2(~setHasAdd, ~setAddSound, ~setAddMono, ~setToList, ~S, ~A, ~str, ~accept,
                      s, fp, 1n+d, Set.to_list(F), Explorer.Explo{Set.new, V, acc, dd}, r, h0, q, c, ae,
                      Both{st_layer(~setToList, S, A, str, s, F, V, acc, dd, h0, d, q, c, stb), rr}))
        case +hh <> +tt:
          match explo:
            case Explorer.Explo{+F, +V, acc, +dd}:
              match acc:
                case True{}:
                  match st:
                    case Both{_, rr}:
                      rr
                case False{}:
                  match st:
                    case Both{stb, rr}:
                      match stb:
                        case Both{pi, wit}:
                          ex2(~setHasAdd, ~setAddSound, ~setAddMono, ~setToList, ~S, ~A, ~str, ~accept,
                            s, 1n+fp, d, tt,
                            Pair2.fst(Explorer.Explo, Explorer.Explo, Explorer.explore.go(S, A, Explorer.Explo, str, accept,
                              Explorer.Guide{_ => False{}, Explorer.Explo.accepted, explo=>r=>_=>_=>explo}, s,
                              Explorer.STR.actions(S,String,A,str,s,hh), r, hh,
                              Explorer.Explo{F, V, False{}, dd}, d)),
                            Pair2.snd(Explorer.Explo, Explorer.Explo, Explorer.explore.go(S, A, Explorer.Explo, str, accept,
                              Explorer.Guide{_ => False{}, Explorer.Explo.accepted, explo=>r=>_=>_=>explo}, s,
                              Explorer.STR.actions(S,String,A,str,s,hh), r, hh,
                              Explorer.Explo{F, V, False{}, dd}, d)),
                            hh, q, c, ae,
                            stp_split(S, A, str, s,
                              Explorer.explore.go(S, A, Explorer.Explo, str, accept,
                                Explorer.Guide{_ => False{}, Explorer.Explo.accepted, explo=>r=>_=>_=>explo}, s,
                                Explorer.STR.actions(S,String,A,str,s,hh), r, hh,
                                Explorer.Explo{F, V, False{}, dd}, d),
                              tt, hh, [], d, c, q,
                              eg(~setHasAdd, ~setAddSound, ~setAddMono, ~S, ~A, ~str, ~accept,
                                s, Explorer.STR.actions(S,String,A,str,s,hh), hh,
                                Explorer.Explo{F, V, False{}, dd}, r, d, tt, q, c, ae,
                                Both{Both{
                                  pi_pop(S, A, str, s, V, F, hh, tt, h0, q, c, pi),
                                  wit_pop(S, A, str, s, F, hh, tt, h0, d, q, c, 0n, wit)}, rr})))

def MDisc(m: Maybe<&2, Nat>) -> Type:
  match m:
    case Some{v}:
      Unit
    case None{}:
      Empty

def mget(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{v}:
      v
    case None{}:
      0n

def fin(
  explo: Explorer.Explo, -ret: Nat, +L: Nat, res: Res(explo, L),
  e: {Some{ret} == Bool.pick(Maybe<&2, Nat>, Explorer.Explo.accepted(explo),
    Some{Explorer.Explo.accepted_depth(explo)}, None{}) : Maybe<&2, Nat>}
) -> Le(ret, L):
  match explo:
    case Explorer.Explo{F, V, acc, dd}:
      match acc:
        case True{}:
          %Equal.sym(Nat, ret, dd, Equal.cong(Maybe<&2, Nat>, Nat, mget, Some{ret}, Some{dd}, e)) : Le(_, L)
          res
        case False{}:
          x : Empty = %e : MDisc(_)
            Unit{}
          Empty.absurd(Le(ret, L), x)

def len_le(-A: Data, +q: List<&2, A>, -ret: Nat, le: Le(ret, endpos(A, q, 0n))) -> Le(ret, List.length(&2, A, q)):
  %Equal.sym(Nat, List.length(&2, A, q), endpos(A, q, 0n), endpos_len(A, q)) : Le(ret, _)
  le

def st0b(
  ~S: Data, ~A: Data, ~str: Explorer.STR<S,String,A>,
  +s: S, +cf: String, +a0: A, +r: +List<A>,
  +pi: PI(S, A, str, s, Set.new, Set.new, Explorer.STR.initial(S,String,A,str,s), cf, [], cf, a0 <> r),
  ci: List.in(String, cf, Explorer.STR.initial(S,String,A,str,s))
) -> St(S, A, str, s, Explorer.Explo.new, Explorer.STR.initial(S,String,A,str,s), cf, [], 1n, cf, a0 <> r):
  match pi:
    case Both{ind, _}:
      Both{
        pi,
        Inl{Both{
          ind,
          Inl{Both{
            Inl{in_to_ind(String, cf, Explorer.STR.initial(S,String,A,str,s), ci)},
            Unit{}}}}}}

def st0(
  ~S: Data, ~A: Data, ~str: Explorer.STR<S,String,A>,
  +s: S, +cf: String, +a0: A, +r: +List<A>,
  v: ExplorerLaws.Valid(S, A, str, s, cf, a0 <> r),
  ci: List.in(String, cf, Explorer.STR.initial(S,String,A,str,s))
) -> St(S, A, str, s, Explorer.Explo.new, Explorer.STR.initial(S,String,A,str,s), cf, [], 1n, cf, a0 <> r):
  st0b(~S, ~A, ~str, s, cf, a0, r,
    pi0(~S, ~A, ~str, s, Explorer.STR.initial(S,String,A,str,s), cf, [], a0 <> r, cf, v), ci)

def ExplorerLaws.shortestPath(
  setHasAdd,setAddSound,setAddMono,setToList,
  S,A,str,accept,s,path,ret,fuel,config,
  configInitial,notTrivial,exploResult,shorterPath,
  validPath
):
  match path:
    case []:
      ae => clash(Empty, accept(s, config), ae, notTrivial)
    case +a0 <> +r:
      +s2 = s
      +cf = config
      +rt = ret
      +fu = fuel
      ae => lt_le_absurd(
        List.length(&2, A, a0 <> r), rt,
        len_le(A, a0 <> r, rt, fin(
          Explorer.explore2(S, A, Explorer.Explo, str, accept,
            Explorer.Guide{_ => False{}, Explorer.Explo.accepted, explo=>r=>_=>_=>explo}, s2, fu, 1n,
            Explorer.STR.initial(S,String,A,str,s2), Explorer.Explo.new, Explorer.Explo.new),
          rt, endpos(A, a0 <> r, 0n),
          ex2(~setHasAdd, ~setAddSound, ~setAddMono, ~setToList, ~S, ~A, ~str, ~accept,
            s2, fu, 1n, Explorer.STR.initial(S,String,A,str,s2), Explorer.Explo.new, Explorer.Explo.new, cf,
            a0 <> r, cf, ae,
            Both{st0(~S, ~A, ~str, s2, cf, a0, r, validPath, configInitial), Unit{}}),
          exploResult)),
        shorterPath)