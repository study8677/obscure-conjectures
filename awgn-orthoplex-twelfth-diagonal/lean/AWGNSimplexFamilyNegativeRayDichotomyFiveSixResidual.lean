import AWGNSimplexFamilyNegativeCompactRayFiveSixResidual
import AWGNSimplexCoveringCompact
import AWGNFourPairsNegativeCompactRaySixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem simplex_family_negative_ray_dichotomy_fiveSixResidual {m n f q : Nat}
    (arity : Fin q→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : (i : Fin q)→Fin (arity i)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fd : ∀ i j k,F i≠A j k)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin q)→Fin (arity i)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (pick : Fin 5→Sigma (fun i : Fin q=>Fin (arity i)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)))
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0) (dp : 0<dot (v D) (v D))
    (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i) (DE : ∀ i,dot (v (A (pick i).1 (pick i).2)) (v D)=0)
    (τ : Nat→Nat) (ts : StrictSteps τ)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v τ)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let U := fun t i=>coordinates (fun j=>Z (τ t) (A i j)) ((pk i).α t)
    let P := fun t i=>orthogonalResidual (fun j=>W (τ t) ((pk i).p j)) ((pk i).h t) (U t i)
    let Raw : Nat→Fin (q+f)→Fin (n+6)→R := fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (F i))
    let _Proj : Nat→Fin (q+f)→Fin (n+6)→R := fun t=>Fin.addCases (P t) (fun i=>Z (τ t) (F i))
    let _limits : Fin (q+f)→Fin (n+6)→R := fun i=>Fin.addCases (fun a=>(pk a).val) y i
    let _Wgt : Fin (q+f)→R := fun i=>Fin.addCases (fun a=>(pk a).weight) (fun _ : Fin f=>1) i
    HasTargetDotEdges (q+f) Raw ∨
      ∃ b : Fin q, (pk b).weight=0 ∧ ∃ r:R,0<r ∧
        (∀ j,(pk b).val j= -(r*v D j)) ∧
        (∀ i,i≠b→0<(pk i).weight ∧ (∀ j,(pk i).val j=0)) ∧
        (∀ i j,y i j=0) := by
  classical
  intro inv wl vl U P Raw Proj limits Wgt
  obtain ⟨c,eq,cn,nz,rel⟩ := simplex_family_on_common_negative_compact_ray_fiveSixResidual arity W W0 WL Z o good
    A ag dis F fg fi fd s K H Q S G fr ω v az l lp lz pick EI D dg dz dp da df DE τ ts pk y yL wl vl
  let qWt := fun t i=>compactSiteWeight (fun _ : Fin 1=>P t i) 0
  let wt : Nat→Fin (q+f)→R := fun t=>Fin.addCases (qWt t) (fun _=>1)
  have wtpos t i : 0<wt t i := Fin.addCases (motive:=fun i=>0<wt t i)
    (fun i=>by simpa only [wt,Fin.addCases_left,qWt] using (compact_weight_positive (fun _ : Fin 1=>P t i) 0))
    (fun _=>by simp only [wt,Fin.addCases_right];grind only) i
  have w0 i : 0≤Wgt i := Fin.addCases (motive:=fun i=>0≤Wgt i)
    (fun i=>by simpa only [Wgt,Fin.addCases_left] using (pk i).weight0)
    (fun _=>by simp only [Wgt,Fin.addCases_right];grind only) i
  have wL i : RealConverges (fun t=>wt t i) (Wgt i) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>wt t i) (Wgt i))
      (fun i=>by simpa only [wt,Wgt,Fin.addCases_left,qWt] using (pk i).weightL)
      (fun _=>by simpa only [wt,Wgt,Fin.addCases_right] using limit_const (1:R)) i
  have vl i j : RealConverges (fun t=>wt t i*Proj t i j) (limits i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>wt t i*Proj t i j) (limits i j)) ?_ ?_ i
    · intro a;simpa only [wt,Proj,limits,qWt,Fin.addCases_left] using (pk a).valL j
    · intro b
      simpa only [wt,Proj,limits,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using
        limit_along_strict_steps _ _ (yL b j) τ ts
  have vL i j : RealConverges (fun t=>wt t i*Proj t i j) (c i*v D j) := by
    rw [←eq];exact vl i j
  rcases compact_negative_ray_routes Raw Proj K wt Wgt c (v D) dp wtpos w0 cn nz wL vL rel with finite|⟨ind,iz,ic,other⟩
  · left
    have existsV i j : ∃ h:R,0≤h ∧ (i≠j→RealConverges (fun t=>dot (Raw t i) (Raw t j)) h) := by
      by_cases g : i=j
      · exact ⟨0,AwgnFieldToolkit.le_refl,fun ne=>False.elim (ne g)⟩
      · obtain ⟨h,h0,hL⟩ := finite.2 i j g
        exact ⟨h,h0,fun _=>hL⟩
    let sc := fun (e : Fin (q+f)×Fin (q+f))=>Classical.choose (existsV e.1 e.2)
    have a := target_dot_edges_of_compression Raw (fun _ (_ : Fin 0)=>0) sc
      (fun i j ne=>(Classical.choose_spec (existsV i j)).2 ne)
      (fun i j ne=>by unfold dot;rw [AwgnFieldProjection.finSum_zero_size];exact (Classical.choose_spec (existsV i j)).1)
    simpa only [Nat.sub_zero] using a
  · right
    have indmacro : ∃ b,ind=Fin.castAdd f b := by
      revert iz
      refine Fin.addCases (motive:=fun i=>Wgt i=0→∃ b,i=Fin.castAdd f b) (fun a _=>⟨a,rfl⟩) ?_ ind
      intro a I
      have I' : (1:R)=0 := by simpa only [Wgt,Fin.addCases_right] using I
      grind only
    obtain ⟨b,hb⟩ := indmacro
    subst ind
    refine ⟨b,by simpa only [Wgt,Fin.addCases_left] using iz,-c (Fin.castAdd f b),by grind only,?_,?_,?_⟩
    · intro j
      have h := eq (Fin.castAdd f b) j
      simp only [Fin.addCases_left] at h
      rw [h]
      grind only
    · intro i hn
      have ne : Fin.castAdd f i≠Fin.castAdd f b := fun he=>hn (Fin.ext (congrArg (fun e : Fin (q+f)=>e.val) he))
      have H := other _ ne
      refine ⟨by simpa only [Wgt,Fin.addCases_left] using H.1,?_⟩
      intro j
      have q := eq (Fin.castAdd f i) j
      simpa only [H.2,AwgnFieldToolkit.zero_mul,Fin.addCases_left] using q
    · intro i j
      have ne : Fin.natAdd q i≠Fin.castAdd f b := by
        intro he
        have a := congrArg Fin.val he
        change q+i.val=b.val at a
        have h:=b.isLt
        omega
      have z := eq (Fin.natAdd q i) j
      simpa only [(other _ ne).2,AwgnFieldToolkit.zero_mul,Fin.addCases_right] using z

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
