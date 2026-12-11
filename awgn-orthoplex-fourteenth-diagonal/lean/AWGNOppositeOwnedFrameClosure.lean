import AWGNOppositeOwnedFinish

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum coordinates CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem weighted_opposite_rays_with_owner_frame {m n k : Nat} (hk : 1≤k)
    {V : Fin m→Fin (n+2)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+2)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (W : Nat→Fin n→Fin (n+2)→R) (hW : ∀ t,CoordinateIndependent (W t))
    (owner : Fin n→CentroidBlock m)
    (A : Fin 2→CentroidBlock m) (F : Fin k→CentroidBlock m) (disj : ∀ i j,A i≠F j)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (W0 : Fin n→Fin (n+2)→R) (hWl : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (s : Nat→R) (K S G H Q M : R)
    (s0 : ∀ t,0≤s t) (sl : RealConverges s 0)
    (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q) (M0 : 0≤M)
    (w : Nat→Fin 2→R) (w0 : ∀ t i,0≤w t i) (wl : ∀ i,RealConverges (fun t=>w t i) 0)
    (va : Fin 2→Fin (n+2)→R) (vf : Fin k→Fin (n+2)→R) (ma : ∀ i,0<coordSize (va i))
    (opp : ∃ p q : R,0<p ∧ 0<q ∧ ∀ j,p*va 0 j+q*va 1 j=0)
    (polar : ∀ i j,dot (va i) (vf j)≤0)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    let prof := fun t B=>centroidRawProfile (Z t B)
    (∀ i j,RealConverges (fun t=>w t i*Z t (A i) j) (va i j)) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) (vf i j)) →
    (∀ i,RealConverges (fun t=>s t*prof t (A i)) 0) →
    (∀ i,RealConverges (fun t=>s t*prof t (F i)) 0) →
    (∀ i,RealConverges (fun t=>s t*prof t (owner i)) 0) →
    (∀ t j,prof t (F j)≤M) →
    (∀ t j,(∀ i,owner j≠A i)→prof t (owner j)≤M) →
    (∀ t i j,dot (Z t (A i)) (Z t (F j))≤K) →
    (∀ t i j,owner i≠owner j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (owner i)) (Z t (owner j)))) →
    (∀ t i j,owner j≠A i→realAbs (dot (W t j) (Z t (A i)))≤(S*s t)*(K-dot (Z t (owner j)) (Z t (A i)))) →
    (∀ t i j,owner i≠F j→realAbs (dot (W t i) (Z t (F j)))≤(S*s t)*(K-dot (Z t (owner i)) (Z t (F j)))) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*prof t (owner i)*prof t (owner j)) →
    (∀ t i j,realAbs (dot (Z t (A i)) (W t j))≤(Q*s t)*prof t (A i)*prof t (owner j)) →
    (∀ t i j,realAbs (dot (Z t (F i)) (W t j))≤(Q*s t)*prof t (F i)*prof t (owner j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>prof t (owner i)*prof t (owner i))≤1/2) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z prof hvA hvF shrA shrF shrW bnd free upper gsharp xsharp ysharp gcoarse xcoarse ycoarse small
  let zs : Nat→Fin (2+k)→Fin (n+2)→R := fun t=>Fin.addCases (fun i=>Z t (A i)) (fun i=>Z t (F i))
  let v : Fin (2+k)→Fin (n+2)→R := Fin.addCases va vf
  let ws : Nat→Fin (2+k)→R := fun t=>Fin.addCases (w t) (fun _ : Fin k=>(1:R))
  let ps : Nat→Fin (2+k)→R := fun t=>Fin.addCases (fun i=>prof t (A i)) (fun i=>prof t (F i))
  have al t i : zs t (generalOppositeAnchor i)=Z t (A i) := by simp [zs,generalOppositeAnchor]
  have fl t i : zs t (generalOppositeResidual i)=Z t (F i) := by simp [zs,generalOppositeResidual]
  have av i : v (generalOppositeAnchor i)=va i := by simp [v,generalOppositeAnchor]
  have fv i : v (generalOppositeResidual i)=vf i := by simp [v,generalOppositeResidual]
  have wa t i : ws t (generalOppositeAnchor i)=w t i := by simp [ws,generalOppositeAnchor]
  have wf t i : ws t (generalOppositeResidual i)=1 := by simp [ws,generalOppositeResidual]
  have pa t i : ps t (generalOppositeAnchor i)=prof t (A i) := by simp [ps,generalOppositeAnchor]
  have pf t i : ps t (generalOppositeResidual i)=prof t (F i) := by simp [ps,generalOppositeResidual]
  have zshr i : RealConverges (fun t=>s t*ps t i) 0 := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [ps,Fin.addCases_left] using shrA i
    · simpa only [ps,Fin.addCases_right] using shrF i
  have zn t i : 0≤ps t i := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [ps,prof,Fin.addCases_left] using centroid_raw_profile_nonneg (Z t (A i))
    · simpa only [ps,prof,Fin.addCases_right] using centroid_raw_profile_nonneg (Z t (F i))
  have zhw t i : 0≤ws t i := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [ws,Fin.addCases_left] using w0 t i
    · simp only [ws,Fin.addCases_right]; grind
  have zh i j : RealConverges (fun t=>ws t i*zs t i j) (v i j) := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [ws,zs,v,Fin.addCases_left] using hvA i j
    · simpa only [ws,zs,v,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using hvF i j
  have zl i j : RealConverges (fun t=>zs t (generalOppositeResidual i) j) (v (generalOppositeResidual i) j) := by
    simpa only [fl,fv] using hvF i j
  have wnA i : RealConverges (fun t=>w t i*prof t (A i)) (coordSize (va i)) := by
    have Q := weighted_site_profile_limit zs (fun t=>w t i) 0 (va i) (generalOppositeAnchor i)
      (fun t=>w0 t i) (wl i) (by simpa only [al] using hvA i)
    simpa only [siteProfile,al,prof,centroidRawProfile,AwgnFieldToolkit.zero_add] using Q
  have wn i : ∃ b,RealConverges (fun t=>ws t i*ps t i) b := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · exact ⟨_,by simpa only [ws,ps,Fin.addCases_left] using wnA i⟩
    · refine ⟨1+coordSize (vf i),?_⟩
      simpa only [ws,ps,prof,Fin.addCases_right,centroidRawProfile,Lean.Grind.Semiring.one_mul] using
        limit_add _ _ _ _ (limit_const (1:R)) (coord_size_general_limit _ _ (hvF i))
  have CG t i j : realAbs (axisDefect (W t) i j)≤H*(s t*prof t (owner i))*(s t*prof t (owner j)) := by
    have E := gcoarse t i j
    grind only
  have CM t l j : realAbs (dot (zs t l) (W t j))≤Q*(s t*prof t (owner j))*ps t l := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) l
    · have E := xcoarse t i j
      simp only [zs,ps,Fin.addCases_left]
      grind only
    · have E := ycoarse t i j
      simp only [zs,ps,Fin.addCases_right]
      grind only
  obtain ⟨J,cJ,no,proj⟩ := opposite_canonical_projection_inputs W W0 hW hWl s
    (fun t i=>prof t (owner i)) H Q shrW zs ws v zhw zh ps wn CG CM
  let E := fun t i=>J.run (W t i)
  obtain ⟨U,HU⟩ := normal_head_eventually_trivial E cJ
  let E' := fun t=>E (t+U)
  let hE' := fun t=>fixed_map_preserves_frame_independence J (W (t+U)) (hW (t+U))
  let Z' := fun t i=>J.run (zs (t+U) i)
  let v' := fun i=>J.run (v i)
  have ec i j : RealConverges (fun t=>E' t i j) (AwgnFieldProjection.basisVec (Fin.castAdd 2 i) j) :=
    convergence_after_common_tail _ _ (cJ i j) U
  have pL i j : RealConverges (fun t=>ws (t+U) i*orthogonalResidual (E' t) (hE' t) (Z' t i) j) (v' i j) :=
    convergence_after_common_tail _ _ (proj i j) U
  have fl' i j : RealConverges (fun t=>Z' t (generalOppositeResidual i) j) (v' (generalOppositeResidual i) j) :=
    convergence_after_common_tail _ _ (J.preserves_limits _ _ (zl i) j) U
  have dir : PlanarAux.OppositePlanarRays (arbitraryOppositePoint (v' (generalOppositeAnchor 0)))
      (arbitraryOppositePoint (v' (generalOppositeAnchor 1))) := by
    obtain ⟨p,q,hp,hq,h⟩ := opp
    have E : vectorMix (va 0) (va 1) p q=fun _=>0 := funext h
    have mix := J.mix_preserve (va 0) (va 1) p q
    rw [E,fixed_orthogonal_map_zero] at mix
    exact ⟨p,q,hp,hq,(congrFun mix (Fin.natAdd n (0:Fin 2))).symm,
      (congrFun mix (Fin.natAdd n (1:Fin 2))).symm⟩
  have nonzero i : ∃ j,v' (generalOppositeAnchor i) j≠0 := by
    classical
    by_cases h : ∃ j,v' (generalOppositeAnchor i) j≠0
    · exact h
    · have Z : J.run (va i)=J.run (fun _=>0) := by
        rw [fixed_orthogonal_map_zero]
        funext j
        by_cases u : J.run (va i) j=0
        · exact u
        · exact False.elim (h ⟨j,by simpa only [v',av] using u⟩)
      have E := orthogonal_map_injective J _ _ Z
      have P := ma i
      rw [E] at P
      unfold coordSize at P
      simp [realAbs,AwgnFieldProjection.finSum_zero] at P <;> grind
  have nx i j : PlanarAux.score (arbitraryOppositePoint (v' (generalOppositeAnchor i)))
      (arbitraryOppositePoint (v' (generalOppositeResidual j)))≤0 := by
    rw [←arbitrary_opposite_point_score (no (generalOppositeAnchor i))]
    unfold v'
    rw [J.dot_preserve,av,fv]
    exact polar i j
  obtain ⟨N,α,LA,ζ,z,vr,D,Dp,α0,α1,la0,bal,lb,cv,rs,geom⟩ :=
    weighted_opposite_normal_scalar_geometry E' hE' (fun t=>HU (t+U) (by omega)) ec Z'
      (fun t=>ws (t+U)) (fun t=>ps (t+U)) (fun t=>s (t+U)) Q
      (fun t=>zn (t+U)) (fun t=>s0 (t+U)) Q0 v' no pL
      (fun t=>wf (t+U)) fl' (fun i=>convergence_after_common_tail _ _ (zshr i) U)
      (fun i=>coordSize (va i)) ma
      (fun i=>by simpa only [wa,pa] using convergence_after_common_tail _ _ (wnA i) U)
      nonzero dir nx
  let shift := fun t=>(t+N)+U
  have sh (f : Nat→R) (a : R) (h : RealConverges f a) : RealConverges (fun t=>f (shift t)) a :=
    convergence_after_common_tail _ _ (convergence_after_common_tail _ _ h U) N
  have g' t i : dot (orthogonalResidual (W (shift t)) (hW (shift t))
      (coordinates (fun j=>Z (shift t) (A j)) (α t)))
      (orthogonalResidual (W (shift t)) (hW (shift t)) (Z (shift t) (F i)))=ζ t*z t i := by
    have H := geom t i
    dsimp [E',Z',E] at H
    simp only [al,fl] at H
    rw [←fixed_orthogonal_map_coordinates,fixed_map_preserves_residual,fixed_map_preserves_residual,J.dot_preserve] at H
    exact H
  have rs' i j : RealConverges (fun t=>dot (Z (shift t) (F i)) (Z (shift t) (F j))) (D*(vr i*vr j)) := by
    have H := rs i j
    dsimp [Z'] at H
    simpa only [fl,J.dot_preserve] using H
  have bal' t i : prof (shift t) (A i)≤LA t*α t i := by simpa only [pa] using bal t i
  have lb' : RealConverges (fun t=>s (shift t)*s (shift t)*(2*(Q*finSum (fun i=>α t i*prof (shift t) (A i))))*LA t) 0 := by
    have H := lb
    simp only [pa] at H
    have F : (fun t=>2*Q*finSum (fun i=>α t i*prof (shift t) (A i))*s (shift t)*s (shift t)*LA t)=
        (fun t=>s (shift t)*s (shift t)*(2*(Q*finSum (fun i=>α t i*prof (shift t) (A i))))*LA t) := by
      funext t;grind only
    rwa [F] at H
  have low := opposite_owned_after_geometry hk C hfull reg ho (fun t=>X (shift t))
    (fun i j=>sh _ _ (hX i j)) (fun t=>T (shift t))
    (fun t=>W (shift t)) (fun t=>hW (shift t)) owner A F disj am fm r ra rf α LA (fun t=>s (shift t)) M K S G H Q
    (fun t=>s0 (shift t)) (sh _ _ sl) S0 G0 H0 Q0 la0 M0 α0 α1
    ζ z vr D Dp cv φ φ0 φ1 (fun i=>sh _ _ (shrA i)) lb' bal'
    (fun t=>bnd (shift t)) (fun t=>free (shift t)) (fun t=>upper (shift t))
    (fun t=>gsharp (shift t)) (fun t=>xsharp (shift t)) (fun t=>ysharp (shift t)) (fun t=>gcoarse (shift t))
    (fun t=>xcoarse (shift t)) (fun t=>ycoarse (shift t)) (fun t=>small (shift t)) g' rs'
  intro ε he
  obtain ⟨J,HJ⟩ := low ε he
  refine ⟨J+(N+U),fun t ht=>?_⟩
  have H := HJ (t-(N+U)) (by omega)
  have E : shift (t-(N+U))=t := by dsimp [shift];omega
  rwa [E] at H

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
