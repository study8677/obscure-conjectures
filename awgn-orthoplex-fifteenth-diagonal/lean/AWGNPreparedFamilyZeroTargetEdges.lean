import AWGNPreparedBoundedCrossTarget
import AWGNPreparedTwoBlockRelativeScore
import AWGNSimplexCoveringCompact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left)

def SimplexCompactCovering.asCrossBudget {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin a→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin d→R}
    (pc : SimplexCompactCovering W W0 Z o good A s K S v id) (sp : ∀ t,0<s t) :
    PreparedBlockCrossBudget W Z o good s K S A pc.α := by
  refine ⟨pc.r,pc.p,pc.loc,pc.po,pc.h,pc.e,(fun t=>s t*pc.b t),(fun t=>s t*s t*pc.coef t),
    pc.e0,(fun t=>mul_nonneg (le_of_lt (sp t)) (pc.b0 t)),
    (fun t=>mul_nonneg (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t))) (pc.coef0 t)),pc.eL,?_,
    pc.coefL,pc.ext,pc.axis,?_⟩
  · have e t : s t*pc.b t/s t=pc.b t := by
      have J := AwgnFieldToolkit.div_mul_cancel (a:=pc.b t) (show s t≠0 by have P:=sp t;grind only)
      grind only
    simpa only [e] using pc.bL
  · intro t i
    have H := mul_le_mul_of_nonneg_left (pc.budget t i) (le_of_lt (sp t))
    simpa only [id,Lean.Grind.Semiring.mul_assoc] using H

set_option maxHeartbeats 10000000 in
theorem prepared_block_family_zero_target_edges {m n d k f : Nat} (a : Fin k→Nat)
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R) (sp : ∀ t,0<s t)
    (A : (i : Fin k)→Fin (a i)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (aa : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (α : Nat→(i : Fin k)→Fin (a i)→R) (αp : ∀ t i j,0≤α t i j) (αm : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,PreparedBlockCrossBudget W Z o good s K S (A i) (fun t=>α t i))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j u,F i≠A j u)
    (cap : ∀ t i j,i≠j→dot (Z t (F i)) (Z t (F j))≤K)
    (f0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0) :
    let U := fun t i=>coordinates (fun j=>Z t (A i j)) (α t i)
    let Rf := fun t i=>orthogonalResidual (fun j=>W t ((P i).p j)) ((P i).hp t) (U t i)
    (∀ i j,RealConverges (fun t=>Rf t i j) 0) →
    HasTargetDotEdges (k+f) (fun t=>Fin.addCases (U t) (fun i=>Z t (F i))) := by
  intro U Rf r0
  let M : Nat→Fin (k+f)→Fin d→R := fun t=>Fin.addCases (U t) (fun i=>Z t (F i))
  let V : Nat→Fin (k+f)→Fin d→R := fun t=>Fin.addCases (Rf t) (fun i=>Z t (F i))
  have vz j l : RealConverges (fun t=>V t j l) 0 :=
    Fin.addCases (motive:=fun j=>RealConverges (fun t=>V t j l) 0)
      (fun j=>by simpa only [V,Fin.addCases_left] using r0 j l)
      (fun j=>by simpa only [V,Fin.addCases_right] using f0 j l) j
  have rel i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (V t i) (V t j)) K := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (V t i) (V t j)) K) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.castAdd f a≠j→RelativeScoreTail (fun t=>dot (M t (Fin.castAdd f a)) (M t j))
        (fun t=>dot (V t (Fin.castAdd f a)) (V t j)) K) ?_ ?_ j
      · intro b ab
        simpa only [M,V,Fin.addCases_left] using two_prepared_blocks_relative_score W Z o good s sp K S
          (A a) (A b) (ag b) (aa b a (fun h=>ab (by rw [h]))) (fun t=>α t a) (fun t=>α t b)
          (fun t=>αp t b) (fun t=>αm t b) (P a) (P b)
      · intro b _
        simpa only [M,V,Fin.addCases_left,Fin.addCases_right] using (P a).external_relative (F b) (fg b) (fa b a)
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.natAdd k a≠j→RelativeScoreTail (fun t=>dot (M t (Fin.natAdd k a)) (M t j))
        (fun t=>dot (V t (Fin.natAdd k a)) (V t j)) K) ?_ ?_ j
      · intro b _
        simpa only [M,V,Fin.addCases_left,Fin.addCases_right] using relative_score_tail_swap_dot _ _ _ _ K
          ((P b).external_relative (F a) (fg a) (fa a b))
      · intro b ab
        simpa only [M,V,Fin.addCases_right] using relative_identity_score
          (fun t=>cap t a b (fun h=>ab (congrArg (Fin.natAdd k) h)))
  have lim i j (ne : i≠j) : RealConverges (fun t=>dot (M t i) (M t j)) 0 := by
    apply relative_score_tail_limit (rel i j ne)
    simpa only [AwgnFieldProjection.dot_zero_right] using limit_dot _ _ _ _ (vz i) (vz j)
  have edge := target_dot_edges_of_compression M (fun _ (_ : Fin 0)=>0) (fun _=>0) lim
    (fun i j _=>by rw [show dot (fun _ : Fin 0=>(0:R)) (fun _=>0)=0 from AwgnFieldProjection.finSum_zero_size _];
                   exact AwgnFieldToolkit.le_refl)
  simpa only [Nat.sub_zero] using edge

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
