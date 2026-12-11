import AWGNThreeTestGramColumns
import AWGNStableThirdReferenceBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)

/-- Third balance on projected sources. The old exterior source is retained
with comparable mass while the final exterior receives positive new mass. -/
theorem boundary_third_macro_three_score_balance {d : Nat}
    (A B : Nat→Fin 2→Fin d→R) (P : Nat→Fin d→R)
    (Re Rp Rq : Nat→Fin d→R) (e p q v : Fin d→R)
    (α u uz : Nat→Fin 2→R) (w r0 : Nat→R) (β : R)
    (vA : Fin 2→Fin d→R) (ap : ∀ t i,0<α t i) (r0p : ∀ t,0<r0 t)
    (u0 : ∀ t i,0<u t i) (uz0 : ∀ t i,0<uz t i) (wp : ∀ t,0<w t)
    (eL : ∀ j,RealConverges (fun t=>Re t j) (e j))
    (pL : ∀ j,RealConverges (fun t=>Rp t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>Rq t j) (q j))
    (al : ∀ i j,RealConverges (fun t=>u t i*A t i j) (vA i j))
    (bl : ∀ i j,RealConverges (fun t=>uz t i*B t i j) (Fin.cases p (fun _ : Fin 1=>q) i j))
    (pl : ∀ j,RealConverges (fun t=>w t*P t j) (v j))
    (Pe : ∀ t j,P t j=α t 0*A t 0 j+α t 1*A t 1 j+r0 t*B t 0 j)
    (S0 : 0<dot e (vA 0)) (S1 : dot e (vA 1)<0)
    (Po : ∀ i,dot p (vA i)=0) (Qo : ∀ i,dot q (vA i)=0)
    (ep : dot e p=0) (eq : dot e q=0) (det : 0<dot p p*dot q q-dot p q*dot p q)
    (bpos : 0<β) (decomp : ∀ j,v j= -(β*q j))
    (small0 : RealConverges (fun t=>uz t 0/(w t*r0 t)) 0)
    (buf : ∀ i,∃ N,∀ t,N≤t→1≤w t*(dot (Re t) (A t 0)-dot (Re t) (A t 1))*α t i) :
    ∃ J : Nat,∃ θ r : Nat→Fin 2→R,
      (∀ t i,α (t+J) i/2≤θ t i ∧ θ t i≤2*α (t+J) i) ∧
      (∀ t,r0 (t+J)/2≤r t 0 ∧ r t 0≤2*r0 (t+J)) ∧
      (∀ t i,0<θ t i ∧ 0<r t i) ∧
      RealConverges (fun t=>w (t+J)*r t 1/uz (t+J) 1) β ∧
      ∀ t j : Nat, ∀ i : Fin 3, j=t+J →
        let T := threeScoreTests (Re j) (Rp j) (Rq j)
        θ t 0*referenceScore T (A j 0) i+θ t 1*referenceScore T (A j 1) i+
        r t 0*referenceScore T (B j 0) i+r t 1*referenceScore T (B j 1) i=0 := by
  let E := fun t=>threeScoreTests (Re t) (Rp t) (Rq t)
  let E0 := threeScoreTests e p q
  let Am := fun t i=>referenceScore (E t) (A t i)
  let Bm := fun t i=>referenceScore (E t) (B t i)
  let Y := fun i=>referenceScore E0 (Fin.cases p (fun _ : Fin 1=>q) i)
  have E_L i j : RealConverges (fun t=>E t i j) (E0 i j) :=
    Fin.cases (eL j) (fun i=>Fin.cases (pL j) (fun _=>qL j) i) i
  have scoreLim (X T : Nat→Fin d→R) (ξ : Nat→R) (x y : Fin d→R)
      (xl : ∀ j,RealConverges (fun t=>X t j) (x j))
      (yl : ∀ j,RealConverges (fun t=>ξ t*T t j) (y j)) :
      RealConverges (fun t=>ξ t*dot (X t) (T t)) (dot x y) := by
    have H := limit_dot _ _ _ _ xl yl
    have E : (fun t=>dot (X t) (fun j=>ξ t*T t j))=(fun t=>ξ t*dot (X t) (T t)) := by
      funext t
      rw [dot_scale_right_real]
    rwa [E] at H
  have hAm i j : RealConverges (fun t=>u t i*Am t i j) (referenceScore E0 (vA i) j) :=
    scoreLim _ _ _ _ _ (E_L j) (al i)
  have hBm i j : RealConverges (fun t=>uz t i*Bm t i j) (Y i j) :=
    scoreLim _ _ _ _ _ (E_L j) (bl i)
  have off i (j : Fin 2) : RealConverges (fun t=>u t i*Am t i j.succ) 0 :=
    Fin.cases (by have H:=hAm i (0:Fin 2).succ;change RealConverges _ (dot p (vA i)) at H;rwa [Po] at H)
      (fun k=>by have H:=hAm i k.succ.succ;change RealConverges _ (dot q (vA i)) at H;rwa [Qo] at H) j
  obtain ⟨dn,dnP,dnL,first⟩ := three_reference_normalized_difference Am u _ _ S0 S1 u0
    (hAm 0 0) (hAm 1 0) off
  have buffer i : ∃ N,∀ t,N≤t→0≤dn t/(w t*α t i) ∧ dn t/(w t*α t i)≤2 :=
    positive_buffer_bounds_normalizer_ratio dn w (fun t=>Am t 0 0-Am t 1 0)
      (fun t=>α t i) dnP wp (fun t=>ap t i) first (buf i)
  have Pm j : RealConverges (fun t=>w t*(α t 0*Am t 0 j+α t 1*Am t 1 j+r0 t*Bm t 0 j)) (referenceScore E0 v j) := by
    have L := scoreLim (fun t=>E t j) P w (E0 j) v (E_L j) pl
    have E' : (fun t=>dot (E t j) (P t))=(fun t=>α t 0*Am t 0 j+α t 1*Am t 1 j+r0 t*Bm t 0 j) := by
      funext t
      have P' : P t=(fun j=>α t 0*A t 0 j+α t 1*A t 1 j+r0 t*B t 0 j) := funext (Pe t)
      rw [P',AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real,dot_scale_right_real]
      rfl
    have Q := congrArg (fun f : Nat→R=>fun t=>w t*f t) E'
    rwa [Q] at L
  obtain ⟨J,δ,b,dl,bL,bp,S⟩ := stable_third_reference_balance Am Bm α uz w dn r0
    (AwgnFieldProjection.basisVec 0) Y (referenceScore E0 v) β ap uz0 wp dnP r0p dnL hBm Pm buffer small0
    (independent_three_test_columns e p q ep eq det) bpos
    (by
      have D := three_test_interior_relation e p q v 0 β (fun j=>by simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using decomp j)
      intro j
      change β*referenceScore E0 q j= -(referenceScore E0 v j)
      simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using D j)
  let θ : Nat→Fin 2→R := fun t=>Fin.cases (α (t+J) 0+δ t*dn (t+J)/w (t+J))
    (fun _=>α (t+J) 1-δ t*dn (t+J)/w (t+J))
  let corr := fun t i=>b t i*uz (t+J) i/w (t+J)
  let r : Nat→Fin 2→R := fun t=>Fin.cases (r0 (t+J)+corr t 0) (fun _=>corr t 1)
  refine ⟨J,θ,r,S.1,S.2.1,S.2.2.1,?_,?_⟩
  · let i : Fin 2 := 1
    change RealConverges (fun t=>w (t+J)*r t i/uz (t+J) i) β
    apply limit_congr_eventually_equal _ _ _ (bL 1)
    refine ⟨0,fun t _=>?_⟩
    have H : r t i*w (t+J)=b t i*uz (t+J) i :=
      AwgnFieldToolkit.div_mul_cancel (by have P:=wp (t+J);grind only)
    have B : (w (t+J)*r t i/uz (t+J) i)*uz (t+J) i=w (t+J)*r t i :=
      AwgnFieldToolkit.div_mul_cancel (by have T:=uz0 (t+J) i;grind only)
    have C : (w (t+J)*r t i/uz (t+J) i-b t i)*uz (t+J) i=0 := by grind only
    by_cases Z : b t i=w (t+J)*r t i/uz (t+J) i
    · exact Z
    · by_cases P : 0<w (t+J)*r t i/uz (t+J) i-b t i
      · have Z := AwgnFieldToolkit.mul_pos P (uz0 (t+J) i);grind only
      · have Z := AwgnFieldToolkit.mul_pos
          (show 0< -(w (t+J)*r t i/uz (t+J) i-b t i) by grind only) (uz0 (t+J) i)
        grind only
  · intro t j i h
    subst j
    exact S.2.2.2 t i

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
