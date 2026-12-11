import AWGNPhysicalOppositePairCompact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent basisVec)
open AwgnFieldToolkit (mul_nonneg le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1600000 in
theorem actual_first_pair_two_polar_compact {m n k : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (s0 : ∀ t,0≤s t) (H0 : 0≤H) (Qp : 0<Q) (S0 : 0≤S) (G0 : 0≤G)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (opp : dot (v (A 1)) (v (A 0))<0)
    (B : Fin 2→CentroidBlock m) (F : Fin k→CentroidBlock m) (f : Fin k→Fin (n+3)→R)
    (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (Bd : ∀ i j,B i≠A j) (Fd : ∀ i j,F i≠A j) (FB : ∀ i j,F i≠B j)
    (bz : ∀ i,ω (B i)=0) (fp : ∀ i,0<ω (F i))
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (AorthB : ∀ i,dot (v (A 0)) (v (B i))=0)
    (AorthF : ∀ i,dot (v (A 0)) (f i)=0)
    (cross : dot (v (B 0)) (v (B 1))≤0)
    (det : 0<dot (v (B 0)) (v (B 0))*dot (v (B 1)) (v (B 1))-
      dot (v (B 0)) (v (B 1))*dot (v (B 0)) (v (B 1))) :
    let N := fun t D=>centroidRawProfile (Z t D)
    (∀ D,good D→RealConverges (fun t=>s t*N t D) 0) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t D,good D→∀ j,realAbs (dot (Z t D) (W t j))≤(Q*s t)*N t D*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i D,good D→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) →
    (∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K) →
    ∃ J : Nat,∃ σ : Nat→Nat,StrictSteps σ ∧
      ∃ α : Nat→Fin 2→R, (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧
      let U := fun t=>coordinates (fun i=>Z (σ t+J) (A i)) (α t)
      let M : Nat→Fin (k+1)→Fin (n+3)→R := fun t=>Fin.cases (U t) (fun i=>Z (σ t+J) (F i))
      ((∃ l : Fin (k+1)→Fin (k+1)→R,
        (∀ i j,0≤l i j) ∧
        (∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (l i j))) ∨
       ∃ r : Nat,∃ p : Fin r→Fin n,
         (∀ i,∃ j,o (p i)=A j) ∧ (∀ i,(∃ j,o i=A j)→∃ q,p q=i) ∧
         ∃ h : ∀ t,CoordinateIndependent (fun i=>W t (p i)),
         ∃ vM : Fin (n+3)→R,∃ Rot : FixedOrthogonalMap (n+3),
           let P := fun t=>orthogonalResidual (fun i=>W (σ t+J) (p i)) (h (σ t+J)) (U t)
           let u := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
           RealConverges u 0 ∧ (∀ j,RealConverges (fun t=>u t*P t j) (vM j)) ∧
           coordSize vM=1 ∧ InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run vM) ∧
           (∀ i,dot vM (v (B i))≤0) ∧ (∀ i,dot vM (f i)≤0)) := by
  intro N shr gc xc sm gs xs cap
  obtain ⟨J,r,p,po,pc,h,α,LA,α0,α1,la0,bal,budget,Rot,a,b,Rbase,a0,b0,al,orth,rl,norm,pown,Ucap,Err,Ax,br⟩ :=
    physical_opposite_pair_owner_setup W W0 hW WL o A Z good og ag s K H Q S G s0 H0 Qp S0 G0
      w ω v w0 wl vl mass az opp shr gc xc sm gs xs cap
  let ZJ := fun t=>Z (t+J)
  let U := fun t=>coordinates (fun i=>ZJ t (A i)) (α t)
  let P := fun t=>orthogonalResidual (fun i=>W (t+J) (p i)) (h (t+J)) (U t)
  let Rm := fun t j=>w (t+J) (A 0)*orthogonalResidual (fun i=>W (t+J) (p i)) (h (t+J)) (ZJ t (A 0)) j
  let g := fun t D=>compactSiteWeight (fun _ : Fin 1=>ZJ t D) 0
  have gpos t D : 0<g t D := compact_weight_positive _ _
  have JL (X : Nat→R) (x : R) (H : RealConverges X x) := convergence_after_common_tail _ _ H J
  have gL (D) (dg : good D) : RealConverges (fun t=>g t D) (ω D) ∧
      (∀ j,RealConverges (fun t=>g t D*ZJ t D j) (v D j)) :=
    inverse_profile_preserves_limits (fun t (_ : Fin 1)=>ZJ t D) (fun t=>w (t+J) D) 0 _ _
      (fun t=>w0 (t+J) D) (JL _ _ (wl D dg)) (fun j=>JL _ _ (vl D dg j)) (mass D dg)
  obtain ⟨σ,ss,L,vM,L0,cL,vL,cmass,plane⟩ := opposite_owner_macro_compact_plane U P Rm
    (fun t=>W (t+J)) (fun t i=>ZJ t (o i)) W0 (fun i=>v (o i))
    (fun t i=>g t (o i)) (fun i=>ω (o i)) a b K (fun i=>∃ j,o i=A j) Rot (v (A 0))
    Rbase (fun i j=>JL _ _ (WL i j)) al b0 pown (fun t i _=>gpos t _)
    (fun i _=>(gL _ (og i)).1) (fun i _=>br _ (og i)) (fun i _ j=>(gL _ (og i)).2 j)
    (fun t i no=>Ucap t _ (og i) (fun j E=>no ⟨j,E⟩))
    (fun t i no=>Err t _ (og i) (fun j E=>no ⟨j,E⟩))
    (fun t i no=>Ax t i (fun j E=>no ⟨j,E⟩)) rl orth
  let pw := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
  have SL (X : Nat→R) (x : R) (H : RealConverges X x) := limit_along_strict_steps X x H σ ss
  have pf i j : RealConverges (fun t=>ZJ (σ t) (F i) j) (f i j) := SL _ _ (JL _ _ (fl i j))
  have pl i : RealConverges (fun t=>g (σ t) (B i)) 0 := by
    have H := (gL (B i) (bg i)).1
    rw [bz] at H
    exact SL _ _ H
  have pL i j : RealConverges (fun t=>g (σ t) (B i)*ZJ (σ t) (B i) j) (v (B i) j) :=
    SL _ _ ((gL _ (bg i)).2 j)
  refine ⟨J,σ,ss,fun t=>α (σ t),fun t=>α0 (σ t),fun t=>α1 (σ t),?_⟩
  by_cases lpos : 0<L
  · left
    let x := fun j=>vM j/L
    have xL j : RealConverges (fun t=>P (σ t) j) (x j) :=
      recovery_limit_when_weight_positive _ _ _ _ lpos cL (vL j)
    have hx : InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run x) := by
      have eq : x=(fun j=>(1/L)*vM j) := by funext j;dsimp [x];grind only
      rw [eq,fixed_orthogonal_map_scale]
      exact scaled_normal_plane _ _ _ plane
    have hrF i : InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run (f i)) := by
      have E j : v (F i) j=ω (F i)*f i j :=
        limit_unique _ _ _ (vl _ (fg i) j) (limit_mul _ _ _ _ (wl _ (fg i)) (fl i j))
      have EQ : v (F i)=(fun j=>ω (F i)*f i j) := funext E
      have H j := norm _ (fg i) j
      refine ⟨fun j=>?_,by rw [Rot.dot_preserve,AorthF]⟩
      have P := H j
      rw [EQ,fixed_orthogonal_map_scale] at P
      by_cases V : Rot.run (f i) (Fin.castAdd 3 j)=0
      · exact V
      · by_cases pos : 0<Rot.run (f i) (Fin.castAdd 3 j)
        · have M := AwgnFieldToolkit.mul_pos (fp i) pos
          grind only
        · have M := AwgnFieldToolkit.mul_pos (fp i)
            (show 0< -(Rot.run (f i) (Fin.castAdd 3 j)) by grind only)
          grind only
    have hbD i : InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run (v (B i))) :=
      ⟨norm _ (bg i),by rw [Rot.dot_preserve,AorthB]⟩
    have ppos D (dg : good D) (Dz : ω D=0) : 0<dot (v D) (v D) := by
      apply centroid_heavy_self_positive
      have M := mass D dg
      rwa [Dz,AwgnFieldToolkit.zero_add] at M
    have rotateW (X : Nat→Fin (n+3)→R) (u : Nat→R) (z : Fin (n+3)→R)
        (hL : ∀ j,RealConverges (fun t=>u t*X t j) (z j)) j :
        RealConverges (fun t=>u t*Rot.run (X t) j) (Rot.run z j) := by
      have L := Rot.preserves_limits _ _ hL j
      have eq : (fun t=>Rot.run (fun j=>u t*X t j) j)=(fun t=>u t*Rot.run (X t) j) := by
        funext t
        rw [fixed_orthogonal_map_scale]
      rwa [eq] at L
    obtain ⟨nonneg,lim⟩ := bounded_pair_two_polar_all_scores
      (fun t=>Rot.run (U (σ t))) (fun t=>Rot.run (P (σ t)))
      (fun t i=>Rot.run (ZJ (σ t) (F i)))
      (fun t=>Rot.run (ZJ (σ t) (B 0))) (fun t=>Rot.run (ZJ (σ t) (B 1)))
      (fun t=>g (σ t) (B 0)) (fun t=>g (σ t) (B 1)) (fun t=>a (σ t)) K
      (Rot.run x) (Rot.run (v (A 0))) (Rot.run (v (B 0))) (Rot.run (v (B 1))) (fun i=>Rot.run (f i))
      (norm _ (ag 0)) (by rw [Rot.dot_preserve];exact ppos _ (ag 0) (az 0))
      hx (hbD 0) (hbD 1) (by rw [Rot.dot_preserve];exact ppos _ (bg 0) (bz 0)) hrF
      (by rwa [Rot.dot_preserve]) (by simpa only [Rot.dot_preserve] using det)
      (pl 0) (pl 1) (fun t=>le_of_lt (gpos _ _)) (fun t=>le_of_lt (gpos _ _))
      (rotateW _ _ _ (pL 0)) (rotateW _ _ _ (pL 1))
      (Rot.preserves_limits _ _ xL) (fun i=>Rot.preserves_limits _ _ (pf i)) (SL _ _ al) (fun t=>a0 (σ t))
      (fun t=>by rw [Rot.dot_preserve];exact Ucap _ _ (bg 0) (Bd 0))
      (fun t=>by rw [Rot.dot_preserve];exact Ucap _ _ (bg 1) (Bd 1))
      (fun t i=>by rw [Rot.dot_preserve];exact cap _ _ _ (bg 0) (fg i) (Ne.symm (FB i 0)))
      (fun t i=>by rw [Rot.dot_preserve];exact cap _ _ _ (bg 1) (fg i) (Ne.symm (FB i 1)))
      (fun t=>by simp only [Rot.dot_preserve];exact Err _ _ (bg 0) (Bd 0))
      (fun t=>by simp only [Rot.dot_preserve];exact Err _ _ (bg 1) (Bd 1))
      (fun t i=>by rw [Rot.dot_preserve];exact Ucap _ _ (fg i) (Fd i))
      (fun t i=>by simp only [Rot.dot_preserve];exact Err _ _ (fg i) (Fd i))
    let z : Fin (k+1)→Fin (n+3)→R := Fin.cases (Rot.run x) (fun i=>Rot.run (f i))
    refine ⟨fun i j=>dot (z i) (z j),nonneg,?_⟩
    intro i j ij
    have E t (i : Fin (k+1)) :
        Fin.cases (Rot.run (U (σ t))) (fun i=>Rot.run (ZJ (σ t) (F i))) i=
          Rot.run (Fin.cases (U (σ t)) (fun i=>ZJ (σ t) (F i)) i) := by
      exact Fin.cases rfl (fun _=>rfl) i
    have K' := lim i j ij
    have Eq : (fun t=>dot (Fin.cases (Rot.run (U (σ t))) (fun i=>Rot.run (ZJ (σ t) (F i))) i)
        (Fin.cases (Rot.run (U (σ t))) (fun i=>Rot.run (ZJ (σ t) (F i))) j))=
        (fun t=>dot (Fin.cases (U (σ t)) (fun i=>ZJ (σ t) (F i)) i)
          (Fin.cases (U (σ t)) (fun i=>ZJ (σ t) (F i)) j)) := by
      funext t
      rw [E,E,Rot.dot_preserve]
    change RealConverges _ (dot (z i) (z j)) at K'
    rwa [Eq] at K'
  · have lz : L=0 := by grind only
    rw [lz] at cL cmass
    rw [AwgnFieldToolkit.zero_add] at cmass
    have pw0 t : 0≤pw t := le_of_lt (compact_weight_positive _ _)
    refine Or.inr ⟨r,p,po,pc,h,vM,Rot,cL,vL,cmass,plane,?_,?_⟩
    · intro i
      exact compact_polar_from_relative_scores (fun t=>U (σ t)) (fun t=>P (σ t))
        (fun t=>ZJ (σ t) (B i)) pw (fun t=>g (σ t) (B i)) (fun t=>a (σ t)) K 0 0
        vM _ cL (pl i) (by grind only) pw0 (fun t=>le_of_lt (gpos _ _)) (SL _ _ al)
        vL (pL i) (fun t=>Ucap _ _ (bg i) (Bd i)) (fun t=>Err _ _ (bg i) (Bd i))
    · intro i
      exact compact_polar_from_relative_scores (fun t=>U (σ t)) (fun t=>P (σ t))
        (fun t=>ZJ (σ t) (F i)) pw (fun _=>1) (fun t=>a (σ t)) K 0 1
        vM _ cL (limit_const 1) (by grind only) pw0 (fun _=>by grind only) (SL _ _ al)
        vL (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using pf i j)
        (fun t=>Ucap _ _ (fg i) (Fd i)) (fun t=>Err _ _ (fg i) (Fd i))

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
