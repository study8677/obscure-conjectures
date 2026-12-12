import AWGNSimplexFamilyCompactPolarGeometrySevenResidual
import AWGNBoundedAnyFamilyFullPolarCone
import AWGNFullPolarDisjointActiveSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 14000000 in
theorem dependent_family_three_guard_full_polar_routes_seven {m n f k : Nat} (a : Fin k→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : (i : Fin k)→Fin (a i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (aa : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j a,F i≠A j a)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin k)→Fin (a i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : Fin 3→CentroidBlock m) (dg : ∀ i,good (D i)) (dz : ∀ i,ω (D i)=0)
    (da : ∀ i j a,D i≠A j a) (df : ∀ i j,D i≠F j)
    (pick : Fin 4→Sigma (fun i : Fin k=>Fin (a i+1)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2))) (DI : CoordinateIndependent (fun i=>v (D i)))
    (ED : ∀ i j,dot (v (A (pick i).1 (pick i).2)) (v (D j))=0)
    (Dn : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v id)
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let U := fun t i=>coordinates (fun j=>Z t (A i j)) ((pk i).α t)
    HasTargetDotEdges (k+f) (fun t=>Fin.addCases (U t) (fun i=>Z t (F i))) ∨
    (∃ b : Fin (k+f)→Fin 3→R,(∀ j a,0≤b j a) ∧
      (∀ j,(Fin.addCases (fun i=>(pk i).val) y : Fin (k+f)→Fin (n+7)→R) j =
        (fun l=> -(coordinates (fun i=>v (D i)) (b j) l))) ∧
      (∀ j a a',b j a=0→0<b j a'→dot (v (D a)) (v (D a'))=0) ∧
    ∃ i : Fin k,(pk i).weight=0 ∧ ∃ c : Fin 3→R,(∀ a,0≤c a) ∧
      (pk i).val=(fun j=> -(coordinates (fun i=>v (D i)) c j)) ∧
      (∃ a,0<c a) ∧
      (∀ a b,c a=0→0<c b→dot (v (D a)) (v (D b))=0) ∧
      (∀ a,0<c a→∀ j,i≠j→dot (v (D a)) (pk j).val=0) ∧
      (∀ a,0<c a→∀ j,dot (v (D a)) (y j)=0) ∧
      (∀ j j',j≠j'→(pk j).weight=0→dot (pk j).val (pk j').val≤0)) := by
  intro inv wl vl U
  let E := fun i=>v (A (pick i).1 (pick i).2)
  let Head := joinVectors W0 E
  let V := fun i=>v (D i)
  let τ : Nat→Nat := id
  let ts : StrictSteps τ := fun t=>Nat.lt_succ_self t
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have normal B (bg : good B) i : dot (W0 i) (v B)=0 :=
    geom.2.1 _ bg (v B) (fun t=>inv t B) (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (vl _ bg) i
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 EI
    (fun i j=>normal _ (ag (pick j).1 (pick j).2) i)
  have hd i j : dot (Head i) (V j)=0 :=
    Fin.addCases (m:=n) (n:=4) (motive:=fun i=>dot (Head i) (V j)=0)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using normal _ (dg j) i)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using ED i j) i
  have facts j := simplex_family_compact_polar_geometry_seven (fun i=>a i+1) W W0 WL Z o good A ag aa F fg fi fa
    s K H Q S G fr ω v az l lp lz pick (D j) (dg j) (dz j) (da j) (df j) τ ts pk y yL wl vl
  obtain ⟨LW,LE,_pol,mass,rel⟩ := facts 0
  let L : Fin (k+f)→Fin (n+7)→R := Fin.addCases (fun i=>(pk i).val) y
  let g : Fin (k+f)→R := Fin.addCases (fun i=>(pk i).weight) (fun _ : Fin f=>1)
  let Pr := fun t i=>orthogonalResidual (fun j=>W t ((pk i).p j)) ((pk i).h t) (U t i)
  let Raw : Nat→Fin (k+f)→Fin (n+7)→R := fun t=>Fin.addCases (U t) (fun i=>Z t (F i))
  let Proj : Nat→Fin (k+f)→Fin (n+7)→R := fun t=>Fin.addCases (Pr t) (fun i=>Z t (F i))
  let ww : Nat→Fin (k+f)→R := fun t=>Fin.addCases
    (fun i=>compactSiteWeight (fun _ : Fin 1=>Pr t i) 0) (fun _ : Fin f=>1)
  have hp a i : dot (V a) (L i)≤0 := (facts a).2.2.1 i
  have hl i j : dot (Head i) (L j)=0 :=
    Fin.addCases (m:=n) (n:=4) (motive:=fun i=>dot (Head i) (L j)=0)
      (fun i=>by simp only [Head,joinVectors,Fin.addCases_left];exact LW i j)
      (fun i=>by simp only [Head,joinVectors,Fin.addCases_right];exact LE i j) i
  have W0' t i : 0≤ww t i := Fin.addCases (motive:=fun i=>0≤ww t i)
    (fun a=>by simpa only [ww,Fin.addCases_left] using le_of_lt (compact_weight_positive (fun _ : Fin 1=>Pr t a) 0))
    (fun _=>by simp only [ww,Fin.addCases_right];grind only) i
  have g0 i : 0≤g i := Fin.addCases (motive:=fun i=>0≤g i)
    (fun a=>by simpa only [g,Fin.addCases_left] using (pk a).weight0)
    (fun _=>by simp only [g,Fin.addCases_right];grind only) i
  have wg i : RealConverges (fun t=>ww t i) (g i) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>ww t i) (g i))
      (fun a=>by simpa only [ww,g,Fin.addCases_left,id] using (pk a).weightL)
      (fun _=>by simpa only [ww,g,Fin.addCases_right] using limit_const (1:R)) i
  have xv i j : RealConverges (fun t=>ww t i*Proj t i j) (L i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>ww t i*Proj t i j) (L i j)) ?_ ?_ i
    · intro a;simpa only [ww,Proj,L,Fin.addCases_left,id] using (pk a).valL j
    · intro b;simpa only [ww,Proj,L,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using yL b j
  have Rl i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Proj t i) (Proj t j)) K :=
    rel i j ne
  rcases bounded_or_active_support_full_polar_any_family Head HI V DI hd Dn Raw Proj K ww g L W0' g0 wg xv
    mass hl hp Rl with out|⟨i,z,c,c0,cv,act,part,perp⟩
  · exact Or.inl out
  · classical
    have all j := ambient_full_polar_negative_cone Head HI V DI hd Dn (L j) (fun i=>hl i j) (fun a=>hp a j)
    let b := fun j=>Classical.choose (all j)
    have bs j := Classical.choose_spec (all j)
    apply Or.inr
    refine ⟨b,(fun j=>(bs j).1),(fun j=>(bs j).2.1),(fun j=>(bs j).2.2),?_⟩
    revert z cv perp
    refine Fin.addCases (m:=k) (n:=f) (motive:=fun i=>g i=0→L i=(fun j=> -(coordinates V c j))→
      (∀ a,0<c a→∀ j,i≠j→dot (V a) (L j)=0)→_) ?_ ?_ i
    · intro i z cv perp
      refine ⟨i,?_,c,c0,?_,act,part,?_,?_,?_⟩
      · simpa only [g,Fin.addCases_left] using z
      · simpa only [L,Fin.addCases_left] using cv
      · intro a hp j ne
        simpa only [V,L,Fin.addCases_left] using perp a hp (Fin.castAdd f j) (fun e=>ne
          (Fin.ext (congrArg (fun i : Fin (k+f)=>i.val) e)))
      · intro a hp j
        have ne : Fin.castAdd f i≠Fin.natAdd k j := by
          intro e
          have h:=congrArg (fun i : Fin (k+f)=>i.val) e
          change i.val=k+j.val at h
          have hi:=i.isLt
          omega
        simpa only [V,L,Fin.addCases_right] using perp a hp _ ne
      · intro j j' jj' jw
        let k₁ := Fin.castAdd f j
        let k₂ := Fin.castAdd f j'
        have kn : k₁≠k₂ := fun e=>jj' (Fin.ext (congrArg (fun u : Fin (k+f)=>u.val) e))
        have kjw : g k₁=0 := by simpa only [k₁,g,Fin.addCases_left] using jw
        have le := normalized_relative_pair_score_nonpositive
          (fun t=>dot (Raw t k₁) (Raw t k₂)) (fun t=>Proj t k₁) (fun t=>Proj t k₂)
          (fun t=>ww t k₁) (fun t=>ww t k₂) K (g k₁) (g k₂) (L k₁) (L k₂)
          (Rl _ _ kn) (fun t=>W0' t k₁) (fun t=>W0' t k₂) (wg _) (wg _)
          (by rw [kjw,AwgnFieldToolkit.zero_mul]) (xv _) (xv _)
        simpa only [L,k₁,k₂,Fin.addCases_left] using le
    · intro i z _ _
      have H : (1:R)=0 := by simpa only [g,Fin.addCases_right] using z
      grind only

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
