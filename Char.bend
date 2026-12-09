import Base

def is_ge(a: Char, b: Char) -> Bool:
  match a b:
    case Chr{codea} Chr{codeb}:
      U32.is_ge(codea, codeb)

def is_le(a: Char, b: Char) -> Bool:
  match a b:
    case Chr{codea} Chr{codeb}:
      U32.is_le(codea, codeb)
