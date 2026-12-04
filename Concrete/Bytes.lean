
/-!
# Numbers as byte strings

Little-endian conversion between natural numbers and byte strings.
-/

namespace Concrete

abbrev Byte := BitVec 8

/-- The `k` low bytes of `n`, lowest first. -/
def leBytes : Nat → Nat → List Byte
  | 0, _ => []
  | k + 1, n => BitVec.ofNat 8 n :: leBytes k (n / 256)

/-- The number with the given bytes, lowest first. -/
def leValue (bs : List Byte) : Nat := bs.foldr (fun b n => b.toNat + 256 * n) 0

theorem length_leBytes (k n : Nat) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

/-- The `k` low bytes of `n` read back give `n` modulo `256 ^ k`. -/
theorem leValue_leBytes_mod (k n : Nat) : leValue (leBytes k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [leBytes, leValue, Nat.mod_one]
  | succ k ih =>
    change (BitVec.ofNat 8 n).toNat + 256 * leValue (leBytes k (n / 256)) = _
    rw [BitVec.toNat_ofNat, ih, show (2 : Nat) ^ 8 = 256 from rfl, Nat.pow_succ,
      Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]

theorem leValue_leBytes {k n : Nat} (h : n < 256 ^ k) : leValue (leBytes k n) = n := by
  rw [leValue_leBytes_mod, Nat.mod_eq_of_lt h]

theorem leBytes_leValue (bs : List Byte) : leBytes bs.length (leValue bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := b.isLt
    change BitVec.ofNat 8 (b.toNat + 256 * leValue bs) ::
      leBytes bs.length ((b.toNat + 256 * leValue bs) / 256) = b :: bs
    have hdiv : (b.toNat + 256 * leValue bs) / 256 = leValue bs := by omega
    rw [hdiv, ih]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega

theorem leValue_append (a b : List Byte) :
    leValue (a ++ b) = leValue a + 256 ^ a.length * leValue b := by
  induction a with
  | nil => simp [leValue]
  | cons x a ih =>
    change x.toNat + 256 * leValue (a ++ b) = (x.toNat + 256 * leValue a) + _
    rw [ih, List.length_cons, Nat.pow_succ, Nat.mul_add, Nat.add_assoc]
    congr 2
    rw [Nat.mul_comm (256 ^ a.length) 256, Nat.mul_assoc]

/-- Byte strings of equal length with equal values are equal. -/
theorem leValue_inj {a b : List Byte} (hl : a.length = b.length) (hv : leValue a = leValue b) :
    a = b := by
  rw [← leBytes_leValue a, ← leBytes_leValue b, hl, hv]

/-- Number of bytes of `n`, by repeated division, with `f` steps at most. -/
def byteLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else byteLenAux f (n / 256) + 1

/-- The number of bytes of `n`: none for zero. -/
def byteLen (n : Nat) : Nat := byteLenAux n n

theorem lt_pow_byteLenAux {f n : Nat} (h : n ≤ f) : n < 256 ^ byteLenAux f n := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst n
    decide
  | succ f ih =>
    unfold byteLenAux
    split
    · subst n
      decide
    · have := ih (n := n / 256) (by omega)
      rw [Nat.pow_succ]
      omega

theorem lt_pow_byteLen (n : Nat) : n < 256 ^ byteLen n := lt_pow_byteLenAux (Nat.le_refl n)

/-- A number as its bytes, lowest first, without trailing zero bytes. -/
def natBytes (n : Nat) : List Byte := leBytes (byteLen n) n

theorem leValue_natBytes (n : Nat) : leValue (natBytes n) = n := leValue_leBytes (lt_pow_byteLen n)

theorem natBytes_injective : Function.Injective natBytes := by
  intro a b h
  rw [← leValue_natBytes a, ← leValue_natBytes b, h]

end Concrete
