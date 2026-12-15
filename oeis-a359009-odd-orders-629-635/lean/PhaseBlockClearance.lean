import AllOrderDigonRotation
namespace A359AllOrder
open IntCap Lean.Grind Lean.Grind.OrderedRing AwgnCompletion
attribute [local instance] Ring.intCast
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

def gridBoxScale (t : Int) (V : IntCap.V) : IntCap.V :=
  ⟨(⟨t,t⟩ : I).mul V.x,(⟨t,t⟩ : I).mul V.y⟩

theorem gridBoxScale_sound (t : Int) {V : IntCap.V} {p : Point RatCompletion} (h : Covers V p) :
    Covers (gridBoxScale t V) (p.scalePow (t:RatCompletion)) := by
  have tr : Contains (⟨t,t⟩ : I) (t:RatCompletion) := ⟨by grind,by grind⟩
  exact ⟨I.mul_sound tr h.1,I.mul_sound tr h.2⟩

def intervalWithin (a b : I) : Bool := decide (b.lo≤a.lo ∧ a.hi≤b.hi)
def phaseBoxWithin (a b : V) : Bool := intervalWithin a.x b.x && intervalWithin a.y b.y

theorem intervalWithin_sound {a b : I} {x : F} (h : intervalWithin a b=true) (m : Contains a x) :
    Contains b x := by
  obtain ⟨k,l⟩ := _root_.of_decide_eq_true h
  exact ⟨Std.le_trans (IntCap.castLE _ _ k) m.1,Std.le_trans m.2 (IntCap.castLE _ _ l)⟩

theorem phaseBoxWithin_sound {a b : V} {x : Point F} (h : phaseBoxWithin a b=true) (m : Covers a x) :
    Covers b x := by
  obtain ⟨k,l⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨intervalWithin_sound k m.1,intervalWithin_sound l m.2⟩

inductive PhaseBlockTree where
  | leaf : Nat → V → PhaseBlockTree
  | node : V → PhaseBlockTree → PhaseBlockTree → PhaseBlockTree

def PhaseBlockTree.box : PhaseBlockTree→V
  | .leaf _ b | .node b _ _ => b

def PhaseBlockTree.leaves : PhaseBlockTree→List Nat
  | .leaf j _ => [j]
  | .node _ t u => t.leaves++u.leaves

def PhaseBlockTree.valid (rootTable : Nat→V) : PhaseBlockTree→Bool
  | .leaf j b => phaseBoxWithin (rootTable j) b
  | .node b t u =>
    (phaseBoxWithin t.box b && phaseBoxWithin u.box b) && (t.valid rootTable && u.valid rootTable)

theorem PhaseBlockTree.leaf_covered {table : Nat→V} (nodes : PhaseBlockTree)
    (ok : nodes.valid table=true) (j : Nat) (m : j∈nodes.leaves) {x : Point F}
    (hx : Covers (table j) x) : Covers nodes.box x := by
  induction nodes with
  | leaf k b =>
    have e : j=k := List.mem_singleton.mp m
    subst j
    exact phaseBoxWithin_sound ok hx
  | node b t u ih₁ ih₂ =>
    obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨B,C⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp g
    rcases List.mem_append.mp m with h|h
    · exact phaseBoxWithin_sound B (ih₁ T h)
    · exact phaseBoxWithin_sound C (ih₂ U h)

def PhaseBlockTree.check (okay : V→Bool) (except : Nat→Bool) : PhaseBlockTree→Bool
  | .leaf j b => except j || okay b
  | .node b t u => okay b || (t.check okay except && u.check okay except)

theorem PhaseBlockTree.classify {table : Nat→V} (nodes : PhaseBlockTree)
    (valid : nodes.valid table=true) (okay : V→Bool) (except : Nat→Bool)
    (checked : nodes.check okay except=true) (j : Nat) (m : j∈nodes.leaves)
    (ne : except j=false) {x : Point F} (hx : Covers (table j) x) :
    ∃ b,okay b=true ∧ Covers b x := by
  induction nodes with
  | leaf k b =>
    have e : j=k := List.mem_singleton.mp m
    subst j
    have e : except k=true ∨ okay b=true := by simpa only [PhaseBlockTree.check,Bool.or_eq_true] using checked
    rcases e with z|z
    · simp [ne] at z
    · exact ⟨b,z,phaseBoxWithin_sound valid hx⟩
  | node b t u ih₁ ih₂ =>
    have e : okay b=true ∨ (t.check okay except && u.check okay except)=true := by
      simpa only [PhaseBlockTree.check,Bool.or_eq_true] using checked
    rcases e with h|h
    · exact ⟨b,h,PhaseBlockTree.leaf_covered (.node b t u) valid j m hx⟩
    · obtain ⟨ht,hu⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨_,g⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨vt,vu⟩ := Bool.and_eq_true_iff.mp g
      rcases List.mem_append.mp m with e|e
      · exact ih₁ vt ht e
      · exact ih₂ vu hu e

def phaseBlockPower (D : Int) (cap a b rotation : V) : I :=
  let Center := rotation.cmul (a.add b)
  ((gridBoxScale D cap).sub Center).normSq.sub (gridBoxScale D (a.sub b)).normSq

theorem phaseBlockPower_sound {D : Int} {cap a b phase : V} {A B X rot : Point RatCompletion}
    (a0 : Covers a (A.scalePow (D:RatCompletion))) (b0 : Covers b (B.scalePow (D:RatCompletion)))
    (p0 : Covers phase (rot.scalePow (D:RatCompletion))) (x0 : Covers cap (X.scalePow (D:RatCompletion)))
    :
    Contains (phaseBlockPower D cap a b phase)
       (((D:RatCompletion)*(D:RatCompletion))*((D:RatCompletion)*(D:RatCompletion))*
         ((X.sub (turn rot (A.add B))).normSq-(A.sub B).normSq)) := by
  have left := V.sub_sound (gridBoxScale_sound D x0) (V.cmul_sound p0 (V.add_sound a0 b0))
  have right := gridBoxScale_sound D (V.sub_sound a0 b0)
  have H := I.sub_sound (V.normSq_sound left) (V.normSq_sound right)
  change Contains (phaseBlockPower D cap a b phase) _ at H
  have eq (t : RatCompletion) :
      (((X.scalePow t).scalePow t).sub ((rot.scalePow t).cmul ((A.scalePow t).add (B.scalePow t)))).normSq -
        (((A.scalePow t).sub (B.scalePow t)).scalePow t).normSq =
      (t*t)*(t*t)*((X.sub (turn rot (A.add B))).normSq-(A.sub B).normSq) := by
    simp only [Point.scalePow,Point.add,Point.sub,Point.normSq,Point.cmul,turn]
    grind only
  rw [eq] at H
  exact H

theorem phaseBlockPower_not_on_rotated_chord
    {D : Int} {cap a b phase : V} {A B X rot : Point RatCompletion}
    (a0 : Covers a (A.scalePow (D:RatCompletion))) (b0 : Covers b (B.scalePow (D:RatCompletion)))
    (p0 : Covers phase (rot.scalePow (D:RatCompletion))) (x0 : Covers cap (X.scalePow (D:RatCompletion)))
    (chk : (phaseBlockPower D cap a b phase).strict=true) :
    (X.sub (turn rot (A.add B))).normSq ≠ (A.sub B).normSq := by
  have hx := I.strict_sound (phaseBlockPower_sound a0 b0 p0 x0) chk
  intro eq
  apply hx
  rw [eq]
  grind only

#print axioms PhaseBlockTree.classify
#print axioms phaseBlockPower_not_on_rotated_chord
end A359AllOrder
