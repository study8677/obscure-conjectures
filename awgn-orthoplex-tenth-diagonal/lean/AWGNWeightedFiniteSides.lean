import AWGNMixedWeightedEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open PlanarAux (Point score perp)
open AwgnFieldProjection (dot coordinates finSum)

theorem finite_side_planar_pairs {α : Type} {k : Nat} (hk : 1≤k)
    (F : List α) (hF : F.Nodup) (z : α→Point)
    (case : (F.length=k+1 ∧ ∃ a : Point,0<score a a ∧ ∀ i∈F,score a (z i)≤0) ∨
      (F.length=k ∧ ∃ a b : Point,score a b≤0 ∧ perp a b≠0 ∧
        ∀ i∈F,score a (z i)≤0 ∧ score b (z i)≤0)) :
    ∃ P : List (α×α), 2*P.length+k=k*k ∧ NoMixedOrientation P ∧
      (∀ e∈P,e.1∈F ∧ e.2∈F ∧ e.1≠e.2) ∧ 0≤PlanarAux.planarListSum z P := by
  rcases case with ⟨L,a,hA,pa⟩|⟨L,a,b,ab,det,pol⟩
  · let b : Point := ⟨-a.x,-a.y⟩
    have b0 : 0<score b b := by
      dsimp [b,score]
      unfold score at hA
      grind
    have pol i (im : i∈F) : 0≤score b (z i) := by
      have H := pa i im
      dsimp [b,score] at *
      grind
    obtain ⟨P,C,D,E,G,H⟩ := PlanarAux.planar_halfplane_select z F hF (by omega) b b0 pol
    have J : F.length-1=k := by omega
    rw [J] at C
    exact ⟨P,C,D,fun e m=>⟨(G e m).1,(G e m).2,E e m⟩,H⟩
  · let P := withinList F
    have H e (em : e∈P) := within_pair_mem F e em
    have C : 2*P.length+k=k*k := by
      have X := within_list_count F
      rw [L] at X
      exact X
    refine ⟨P,C,within_oriented_unique F hF,fun e em=>⟨(H e em).1,(H e em).2.1,
      (H e em).2.2 hF⟩,?_⟩
    apply PlanarAux.planar_fold_nonneg
    intro e em
    have A := pol e.1 (H e em).1
    have B := pol e.2 (H e em).2.1
    exact PlanarAux.planar_nonacute_rays_acute_polar _ _ _ _ ab det A.1 A.2 B.1 B.2

/-- Weighted geometry of the one-ray and the independent-two-ray unbounded
cases. The finite centroids alone provide all necessary selected edges. -/
theorem weighted_finite_side_lower {m n k : Nat} (hk : 1≤k)
    (X : Nat→Fin m→Fin (n+2)→R) (T : Nat→R)
    (L F : List (CentroidBlock m)) (hF : F.Nodup) (sub : F⊆L)
    (hSites : (L.flatMap (fun B=>List.ofFn B.ix)).Nodup)
    (w : (B : CentroidBlock m)→Nat→Fin (B.n+1)→R)
    (hm : ∀ B∈L,∀ t,finSum (w B t)=1)
    (hweight : ∀ η:R,0<η→∃ N,∀ t,N≤t→
      (∀ B∈L,∀ i,0≤w B t i) ∧
      (∀ B∈L,∀ D∈L,∀ i j,w B t i*w D t j≤1/4+η))
    (v : CentroidBlock m→Fin (n+2)→R)
    (hv : ∀ B∈F,∀ j,RealConverges (fun t=>T t*
      coordinates (fun i=>X t (B.ix i)) (w B t) j) (v B j))
    (hz : ∀ B∈F,∀ i : Fin n,v B (Fin.castAdd 2 i)=0)
    (case : (F.length=k+1 ∧ ∃ a : Point,0<score a a ∧
        ∀ i∈F,score a (arbitraryOppositePoint (v i))≤0) ∨
      (F.length=k ∧ ∃ a b : Point,score a b≤0 ∧ perp a b≠0 ∧
        ∀ i∈F,score a (arbitraryOppositePoint (v i))≤0 ∧
          score b (arbitraryOppositePoint (v i))≤0))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  obtain ⟨P,C,du,me,good⟩ := finite_side_planar_pairs hk F hF
    (fun i=>arbitraryOppositePoint (v i)) case
  have J := congrArg (fun a : Nat=>(a:R)) C
  rw [natr_add,natr_mul,natr_mul] at J
  have count : 4*((k:R)*(k:R)-(k:R))≤8*(P.length:R) := by grind
  have S : 0≤(P.map (fun e=>dot (v e.1) (v e.2))).foldr (·+·) 0 := by
    have E : (P.map (fun e=>dot (v e.1) (v e.2)))=
        P.map (fun e=>score (arbitraryOppositePoint (v e.1)) (arbitraryOppositePoint (v e.2))) :=
      List.map_congr_left (fun e em=>arbitrary_opposite_point_score (hz e.1 (me e em).1))
    rw [E]
    exact good
  exact weighted_selected_convergent_block_lower hk X T L hSites w hm hweight v P count du
    (fun e em=>⟨sub (me e em).1,sub (me e em).2.1,(me e em).2.2⟩) S
    (fun B _ H=>by
      obtain ⟨e,em,A|A⟩ := H
      · exact hv B (A.symm ▸ (me e em).1)
      · exact hv B (A.symm ▸ (me e em).2.1))
    φ φ0 φ1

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
