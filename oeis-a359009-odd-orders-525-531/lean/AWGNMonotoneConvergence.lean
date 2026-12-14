import AWGNLimitAlgebra

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem natr_add (a b : Nat) : ((a+b:Nat):R)=(a:R)+(b:R) := by
  change ofRat ((a+b:Nat):Rat)=ofRat (a:Rat)+ofRat (b:Rat)
  rw [←ofRat_add]
  congr 1
  push_cast
  rfl

theorem natural_strictly_above_real (x : R) : ∃ n:Nat,x<(n:R) := by
  obtain ⟨q,hq,_⟩ := rational_approx_bounds x 1 (by decide)
  let z := Rat.ceil (q+1)
  refine ⟨z.natAbs,?_⟩
  have A : q+1≤(z:Rat) := Rat.le_ceil
  have B : (z:Rat)≤(z.natAbs:Rat) := by
    change (z:Rat)≤((z.natAbs:Int):Rat)
    exact Rat.intCast_le_intCast.mpr Int.le_natAbs
  have H := (rat_le_iff (q+1) (z.natAbs:Rat)).mpr (Rat.le_trans A B)
  rw [ofRat_add] at H
  change x<ofRat (z.natAbs:Rat)
  grind

theorem monotone_bounded_real_cauchy (f : Nat→R) (M : R)
    (hm : ∀ a b,a≤b→f a≤f b) (hb : ∀ n,f n≤M) : RealCauchy f := by
  classical
  intro ε hε
  by_cases H : ∃ N,∀ a b,N≤a→N≤b→f a-f b<ε
  · exact H
  · exfalso
    have step n : ∃ m,f n+ε≤f m := by
      by_cases H' : ∃ m,f n+ε≤f m
      · exact H'
      · exfalso
        apply H
        refine ⟨n,fun a b ha hb=>?_⟩
        have Q := hm n b hb
        have P : ¬f n+ε≤f a := fun T=>H' ⟨a,T⟩
        grind
    let next := fun t=>Classical.choose (step t)
    have hn n : f n+ε≤f (next n) := Classical.choose_spec (step n)
    let g : Nat→Nat := fun n=>Nat.rec 0 (fun _ prev=>next prev) n
    have H' (n : Nat) : f 0+(n:R)*ε≤f (g n) := by
      induction n with
      | zero =>
        change f 0+(0:R)*ε≤f 0
        grind
      | succ n ih =>
        have J := hn (g n)
        change f (g n)+ε≤f (g (n+1)) at J
        have E : ((n+1:Nat):R)=(n:R)+1 := natr_add n 1
        change f 0+((n+1:Nat):R)*ε≤f (g (n+1))
        rw [E]
        grind
    obtain ⟨n,G⟩ := natural_strictly_above_real ((M-f 0)/ε)
    have E : ((M-f 0)/ε)*ε=M-f 0 := AwgnFieldToolkit.div_mul_cancel (by grind)
    have T := AwgnFieldToolkit.mul_pos hε (show 0<(n:R)-(M-f 0)/ε by grind)
    have J := H' n
    have L := hb (g n)
    grind

theorem monotone_bounded_real_converges (f : Nat→R) (M : R)
    (hm : ∀ a b,a≤b→f a≤f b) (hb : ∀ n,f n≤M) : ∃ y:R,RealConverges f y :=
  cauchy_complete f (monotone_bounded_real_cauchy f M hm hb)

theorem limit_of_nondecreasing_ge_term (f : Nat→R) (a : R)
    (hl : RealConverges f a) (hm : ∀ i j,i≤j→f i≤f j) (n : Nat) : f n≤a :=
  limit_preserves_le (fun _=>f n) f (f n) a (limit_const _) hl ⟨n,fun i hi=>hm n i hi⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
