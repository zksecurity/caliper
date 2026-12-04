import Concrete.Bytes

/-!
# Digests as hexadecimal

A digest is a number whose 32 little-endian bytes are the SHA3-256 output. `toHex` writes
those bytes in order, two lowercase hexadecimal digits each, as SHA3 tools print them; the
numeral of the same digest reads in the opposite byte order. `ofHex?` reads such a string back.
-/

namespace Concrete

/-- Two lowercase hexadecimal digits for a byte. -/
def byteHex (b : Nat) : String := String.ofList [Nat.digitChar (b / 16 % 16), Nat.digitChar (b % 16)]

/-- A digest in the usual SHA3-256 notation: its 32 bytes in order, 64 hexadecimal digits. -/
def toHex (d : Nat) : String := String.join ((leBytes 32 d).map fun b => byteHex b.toNat)

/-- The value of a hexadecimal digit. -/
def hexValue? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Bytes from pairs of hexadecimal digits. -/
def hexBytes? : List Char → Option (List Nat)
  | [] => some []
  | [_] => none
  | a :: b :: rest => do
    let hi ← hexValue? a
    let lo ← hexValue? b
    let tail ← hexBytes? rest
    return (16 * hi + lo) :: tail

/-- A digest from the usual SHA3-256 notation: exactly 64 hexadecimal digits. -/
def ofHex? (s : String) : Option Nat := do
  let bytes ← hexBytes? s.toList
  if bytes.length = 32 then
    return bytes.foldr (fun b n => b + 256 * n) 0
  else
    none

end Concrete
