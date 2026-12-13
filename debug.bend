# Debugging, as Haskell's Debug.Trace. trace(T, msg, x) is x: everywhere
# (the bend CLI, C, a proof) msg is built and dropped. In the workshop's
# runs, it prints "trace: msg" to the output (stderr) and stops at a
# debugger statement, which the browser's developer tools break on when
# they are open (F12; the code is bend-program.js, the call one step out).
# Bend is strict: msg is built at the call, x first.
#
#   import ./debug.bend as Debug
#   Debug.trace(Nat, "n = " ++ Nat.show(n), f(n))

import Base
import ./lib.bend as L

# x, for a type of Data (Nat, U32, a list, a type of yours)
def trace(-A: Type, msg: String, x: A) -> A:
  x

# x, for any kind: a the quantity (&0, &1 or &2), as List.length takes it
def trace_at(-a: Quant, -A: Kind(a), msg: String, x: A) -> A:
  x

def ctrace(
  -A: Data, cond: Bool, msg: A->String, +x: A
)->A:
  L.If(
    A,
    cond,
    _=>trace(
      A, msg(x), x
    ),
    _=>x
  )

def debug(
  -A: Data,
  msg: String,
  show: A -> String,
  +x: A
) -> A:
  trace(A, msg ++ ": " ++ show(x), x)

def cdebug(
  -A: Data,
  cond: Bool,
  msg: A->String,
  show: A -> String,
  +x: A
) -> A:
  L.If(
    A,
    cond,
    _=>trace(A, msg(x) ++ ": " ++ show(x), x),
    _=>x
  )
