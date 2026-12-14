import RootIntegerSparsePoly
namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion
local notation "𝟙" => (Point.one : Point R)
local notation "𝟘" => (⟨0,0⟩ : Point R)
local infixl:70 " *ₚ " => turn
local infixl:65 " +ₚ " => Point.add
local infixl:65 " -ₚ " => Point.sub

def RootSparse.diff (p q : RootSparse) : RootSparse := p++q.neg

def RootSparse.unitPoly : RootSparse := [(1,0)]

def RootSparse.cyclePoly (n : Nat) : RootSparse := [(1,n),(-1,0)]

def RootSparse.prodList : List RootSparse→RootSparse
  | [] => RootSparse.unitPoly
  | p::ps => p.prod (RootSparse.prodList ps)

theorem RootSparse.eval_diff (g : Point R) (p q : RootSparse) :
    (p.diff q).evalAt g=p.evalAt g -ₚ q.evalAt g := by
  rw [RootSparse.diff,RootSparse.eval_append,RootSparse.eval_neg]
  apply point_ext_rc <;> grind only [Point.add,Point.sub]

theorem RootSparse.eval_mono (g : Point R) (c : Int) (k : Nat) :
    RootSparse.evalAt g [(c,k)]=scale (c:R) (g.cpow k) := by
  apply point_ext_rc <;> grind only [RootSparse.evalAt,Point.add]

theorem RootSparse.eval_unitPoly (g : Point R) : RootSparse.unitPoly.evalAt g=𝟙 := by
  rw [RootSparse.unitPoly,RootSparse.eval_mono]
  change scale (1:R) 𝟙=𝟙
  apply point_ext_rc <;> grind only [scale,Point.one]

theorem RootSparse.eval_cyclePoly (g : Point R) (n : Nat) :
    (RootSparse.cyclePoly n).evalAt g=g.cpow n -ₚ 𝟙 := by
  unfold RootSparse.cyclePoly
  have e : RootSparse.evalAt g [(1,n),(-1,0)]=RootSparse.evalAt g [(1,n)] +ₚ
      RootSparse.evalAt g [(-1,0)] :=
    RootSparse.eval_append g [(1,n)] [(-1,0)]
  rw [e,RootSparse.eval_mono,RootSparse.eval_mono]
  change scale (1:R) (g.cpow n) +ₚ scale (-1:R) 𝟙=g.cpow n -ₚ 𝟙
  apply point_ext_rc <;> grind only [scale,Point.one,Point.add,Point.sub]

theorem root_power_power (g : Point R) (d k : Nat) :
    (g.cpow d).cpow k=g.cpow (d*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (g.cpow d).cpow k *ₚ g.cpow d=g.cpow (d*(k+1))
    rw [ih,Nat.mul_succ,turn_pows]

theorem Polygon.power_minus_one_mod_unit {n} (P : Polygon n) {m : Int}
    (d k : Nat) (lo : 0<d) (hi : d<n) (period : (d*k)%n=0)
    (r s : Int) (bez : -(k:Int)*r-1=m*s) :
    RootModUnit P m (P.gen.cpow d -ₚ 𝟙) := by
  have hn : 0<n := Nat.zero_lt_of_lt hi
  have ne : P.gen.cpow d≠𝟙 := by
    intro h
    have e : P.vert ⟨d,hi⟩=P.vert ⟨0,hn⟩ := h
    have z := congrArg Fin.val (P.vert_injective e)
    exact (Nat.ne_of_gt lo) z
  have pk : (P.gen.cpow d).cpow k=𝟙 := by
    rw [root_power_power,←P.gen_pow_mod,period]
    rfl
  exact root_geom_unit_mod hn _ (.vertex ⟨d,hi⟩) k ne pk _ _ bez

def RootModFactorSpec (n : Nat) (m : Int) (d : Nat) : Prop :=
  0<d ∧ d<n ∧ ∃ k : Nat, (d*k)%n=0 ∧ ∃ r s : Int, -(k:Int)*r-1=m*s

theorem Polygon.primitive_factor_mod_unit {n} (P : Polygon n) (hn : 0<n) (m : Int)
    (ds : List Nat) (valid : ∀ d∈ds,RootModFactorSpec n m d) :
    RootModUnit P m ((RootSparse.prodList (ds.map RootSparse.cyclePoly)).evalAt P.gen) := by
  induction ds with
  | nil =>
    simp only [List.map_nil,RootSparse.prodList,RootSparse.eval_unitPoly]
    exact RootModUnit.one _ hn _
  | cons d ds ih =>
    obtain ⟨lo,hi,k,pk,r,s,bez⟩ := valid d List.mem_cons_self
    have one := P.power_minus_one_mod_unit d k lo hi pk r s bez
    simp only [List.map_cons,RootSparse.prodList,RootSparse.eval_prod,RootSparse.eval_cyclePoly]
    exact one.mul (ih (fun d hd=>valid d (List.mem_cons_of_mem _ hd)))
      (RootSparse.integral_eval P hn (RootSparse.prodList (ds.map RootSparse.cyclePoly)))

def RootSparse.bezoutDiff (F A : RootSparse) (ds : List Nat) : RootSparse :=
  (A.prod F).diff (RootSparse.prodList (ds.map RootSparse.cyclePoly))

theorem Polygon.sparse_modular_certificate_nonzero {n} (P : Polygon n) (hn : 0<n)
    (m : Int) (hm : 2≤m) (F A : RootSparse) (ds : List Nat)
    (valid : ∀ d∈ds,RootModFactorSpec n m d)
    (cert : ∀ i : Fin n, ((F.bezoutDiff A ds).coeffMod n i)%m=0) :
    ¬RootDivisible P m (F.evalAt P.gen) := by
  intro z
  let H := RootSparse.prodList (ds.map RootSparse.cyclePoly)
  have hH := P.primitive_factor_mod_unit hn m ds valid
  have e := RootSparse.eval_coeffMod_divisible P hn m (F.bezoutDiff A ds) (fun i=>
    Int.dvd_iff_emod_eq_zero.mpr (cert i))
  change RootDivisible P m ((A.prod F).diff H |>.evalAt P.gen) at e
  rw [RootSparse.eval_diff,RootSparse.eval_prod] at e
  have aI := A.integral_eval P hn
  have s := z.mul aI
  rw [rootTurn_comm (F.evalAt P.gen) (A.evalAt P.gen)] at s
  have h := s.sub e
  have q : A.evalAt P.gen *ₚ F.evalAt P.gen -ₚ
      (A.evalAt P.gen *ₚ F.evalAt P.gen -ₚ H.evalAt P.gen)=H.evalAt P.gen := by
    apply point_ext_rc <;> grind only [Point.sub]
  rw [q] at h
  exact hH.not_divisible hn hm h

#print axioms Polygon.sparse_modular_certificate_nonzero
end A359AllOrder
