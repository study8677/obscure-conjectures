import N1155RootEnclosures
import OddGridIntegerLight1155

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 3500000

def WitnessBox1155 (i : Fin 1155) : V := N1155.highTable i.val

theorem witness_boxes_sound1155 (P : Polygon 1155)
    (H : Covers N1155.seedBox (P.gen.scalePow (N1155.seedScale:R))) :
    ∀ i,Covers (WitnessBox1155 i) ((P.vert i).scalePow (N1155.seedScale:R)) :=
  fun i=>N1155.rootHighFromSeed P.gen H i.val (Nat.le_of_lt i.isLt)

structure GridWitness1155 where
  d : Nat
  e : Nat
  i : Nat
  a : Fin 1155
  b : Fin 1155
  c : Fin 1155
  d' : Fin 1155
  revNeg : Bool
  revPos : Bool
  neg : Fin 1155
  pos : Fin 1155

def orientedA1155 (a b : Fin 1155) (r : Bool) := if r then b else a
def orientedB1155 (a b : Fin 1155) (r : Bool) := if r then a else b

theorem orientation_relation1155 (a b : Fin 1155) (r : Bool) :
    (orientedA1155 a b r=a ∧ orientedB1155 a b r=b) ∨
    (orientedA1155 a b r=b ∧ orientedB1155 a b r=a) := by
  cases r
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

def GridWitness1155.G (W : GridWitness1155) : I :=
  oddGridPowerBox N1155.seedScale
    (WitnessBox1155 (orientedA1155 W.a W.b W.revNeg)) (WitnessBox1155 (orientedB1155 W.a W.b W.revNeg))
    (WitnessBox1155 W.neg) (WitnessBox1155 W.c) (WitnessBox1155 W.d')

def GridWitness1155.H (W : GridWitness1155) : I :=
  oddGridPowerBox N1155.seedScale
    (WitnessBox1155 (orientedA1155 W.a W.b W.revPos)) (WitnessBox1155 (orientedB1155 W.a W.b W.revPos))
    (WitnessBox1155 W.pos) (WitnessBox1155 W.c) (WitnessBox1155 W.d')

def GridWitness1155.ok (W : GridWitness1155) : Bool :=
  decide (W.neg≠orientedB1155 W.a W.b W.revNeg ∧ W.pos≠orientedB1155 W.a W.b W.revPos ∧
    W.G.hi<0 ∧ 0<W.H.lo)

theorem checked_grid_exclusion1155 (P : Polygon 1155)
    (H : Covers N1155.seedBox (P.gen.scalePow (N1155.seedScale:R)))
    (W : GridWitness1155) (ok : W.ok=true) (ab : W.a≠W.b) (cd : W.c≠W.d')
    (S : PlaneSet) (con : Connected S) (reg : ∀ x,S x→regular P.carriers P.marks x)
    (p q : Point R) (pq : p≠q) (pc : BoxClosure S p) (qc : BoxClosure S q) :
    let A := P.chord W.a W.b ab
    let B := P.chord W.c W.d' cd
    A≠B→A.has p→B.has p→A.has q→B.has q→(∀ x,S x→A.has x)→False := by
  dsimp only
  intro ne ap bp aq bq on
  obtain ⟨gn,hn,g,h⟩ := _root_.of_decide_eq_true ok
  exact P.grid_integer_row_excludes_boundary N1155.seedScale (by decide) WitnessBox1155
    (witness_boxes_sound1155 P H) W.a W.b W.c W.d' _ _ W.neg _ _ W.pos
    ab cd ne (orientation_relation1155 _ _ _) gn (orientation_relation1155 _ _ _) hn g h
    S con on reg p q pq ap bp aq bq pc qc

#print axioms checked_grid_exclusion1155
end Recovery1155
