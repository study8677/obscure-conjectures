import AWGNTwoPairsTwoRegularCompactPolar

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem two_bounded_pairs_two_regular_target_edges {m n f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→Fin 2→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fd : ∀ i j k,F i≠A j k)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : Fin 2→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : Fin 2→CentroidBlock m) (dg : ∀ k,good (D k)) (dz : ∀ k,ω (D k)=0)
    (da : ∀ k i j,D k≠A i j) (df : ∀ k i,D k≠F i)
    (τ : Nat→Nat) (ts : StrictSteps τ)
    (pk : ∀ i,PairCoveringCompactOnFour W W0 Z o good (A i) s K S v τ)
    (y : Fin f→Fin (n+4)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (ei : CoordinateIndependent (fun i=>v (A i 0)))
    (di : CoordinateIndependent (fun j=>v (D j)))
    (ad : ∀ i j,dot (v (A i 0)) (v (D j))=0)
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (bounded : ∀ i,0<(pk i).weight) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let U := fun t i=>coordinates (fun j=>Z (τ t) (A i j)) ((pk i).α t)
    let _P := fun t i=>orthogonalResidual (fun j=>W (τ t) ((pk i).p j)) ((pk i).h t) (U t i)
    let Raw : Nat→Fin (2+f)→Fin (n+4)→R := fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (F i))

    HasTargetDotEdges (f+2) Raw ∧
    (∀ i j,i≠j→∃ L:R,0≤L ∧ RealConverges (fun t=>dot (Raw t i) (Raw t j)) L) := by
  intro inv wl vl U P Raw
  let Proj : Nat→Fin (2+f)→Fin (n+4)→R := fun t=>Fin.addCases (P t) (fun i=>Z (τ t) (F i))
  let limits : Fin (2+f)→Fin (n+4)→R :=
    fun i=>Fin.addCases (fun a j=>(pk a).val j/(pk a).weight) y i
  let c : Fin (2+f)→Fin (n+4)→R := fun i=>Fin.addCases (fun a=>(pk a).val) y i
  let b : Fin (2+f)→R := Fin.addCases (fun a=>(pk a).weight) (fun _ : Fin f=>1)
  have bp i : 0<b i := Fin.addCases (motive:=fun i=>0<b i)
    (fun a=>by simpa only [b,Fin.addCases_left] using bounded a)
    (fun _=>by simp only [b,Fin.addCases_right];grind only) i
  have ls i : limits i=(fun j=>((1:R)/b i)*c i j) := by
    refine Fin.addCases (motive:=fun i=>limits i=(fun j=>((1:R)/b i)*c i j)) ?_ ?_ i
    · intro a
      funext j
      simp only [limits,c,b,Fin.addCases_left]
      grind only
    · intro a
      funext j
      simp only [limits,c,b,Fin.addCases_right]
      grind only
  obtain ⟨zW,zE,polD,DR,Rel⟩ :=
    two_pairs_two_regular_compact_polar_geometry W W0 WL Z o good A ag dis F fg fi fd s K H Q S G fr ω v az l lp lz
      D dg dz da df τ ts pk y yL wl vl
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have EW i j : dot (W0 i) (v (A j 0))=0 := geom.2.1 _ (ag j 0) _ (fun t=>inv t (A j 0))
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (vl _ (ag j 0)) i
  let Head : Fin (n+2)→Fin (n+4)→R := joinVectors W0 (fun i=>v (A i 0))
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 ei EW
  have Vn i j : dot (Head i) (v (D j))=0 :=
    Fin.addCases (motive:=fun i=>dot (Head i) (v (D j))=0)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using DR j i)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using ad i j) i
  have LS i j : dot (Head i) (limits j)=0 := by
    rw [ls j,dot_scale_right_real]
    have Z0 : dot (Head i) (c j)=0 := Fin.addCases (motive:=fun i=>dot (Head i) (c j)=0)
      (fun k=>by simpa only [Head,joinVectors,Fin.addCases_left] using zW j k)
      (fun k=>by simpa only [Head,joinVectors,Fin.addCases_right] using zE j k) i
    rw [Z0,AwgnFieldToolkit.mul_zero]
  have pol j i : dot (v (D j)) (limits i)≤0 := by
    rw [ls i,dot_scale_right_real]
    have s := AwgnFieldToolkit.mul_nonneg (le_of_lt (inverse_positive_of_positive _ (bp i)))
      (show 0≤ -(dot (v (D j)) (c i)) by have P:=polD j i;grind only)
    grind only
  have zL i j : RealConverges (fun t=>Proj t i j) (limits i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>Proj t i j) (limits i j)) ?_ ?_ i
    · intro a
      simpa only [Proj,limits,Fin.addCases_left] using
        recovery_limit_when_weight_positive _ _ _ _ (bounded a) (pk a).weightL ((pk a).valL j)
    · intro a
      simpa only [Proj,limits,Fin.addCases_right] using limit_along_strict_steps _ _ (yL a j) τ ts
  have lim i j (ne : i≠j) : RealConverges (fun t=>dot (Raw t i) (Raw t j)) (dot (limits i) (limits j)) :=
    relative_score_tail_limit (Rel i j ne) (limit_dot _ _ _ _ (zL i) (zL j))
  obtain ⟨Q0,gram,ind⟩ := fixed_normal_subspace_dot_compression (d:=2) Head HI
  have VI := ind (fun j=>v (D j)) (fun i j=>Vn j i) di
  obtain ⟨p,mono⟩ := polar_projection_compress_dominance (p:=2) (d:=0)
    (fun i=>Q0 (v (D i))) VI
    (fun i j ne=>by rw [gram (v (D i)) (v (D j)) (fun k=>Vn k i)];exact off i j ne)
    (fun j=>Q0 (limits j))
    (fun i j=>by rw [gram (v (D i)) (limits j) (fun k=>Vn k i)];exact pol i j)
  have E := target_dot_edges_of_compression Raw p (fun e=>dot (limits e.1) (limits e.2)) lim
    (fun i j _=>by have H:=mono i j;rwa [gram (limits i) (limits j) (fun k=>LS k i)] at H)
  refine ⟨by rwa [show 2+f-(0:Nat)=f+2 by omega] at E,?_⟩
  intro i j ne
  refine ⟨_,?_,lim i j ne⟩
  have J := mono i j
  rw [gram (limits i) (limits j) (fun k=>LS k i)] at J
  have eq : dot (p i) (p j)=0 := AwgnFieldProjection.finSum_zero_size _
  rwa [eq] at J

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
