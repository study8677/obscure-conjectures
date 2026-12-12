import AWGNOwnedDegenerateFrameClosure
import AWGNSpanningActualClosure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 1000000 in
/-- All-singular degeneration with a heavy antipodal pair and a singleton. -/
theorem all_singular_degenerate_three_lower {m n k : Nat}
    {V : Fin m→Fin (n+2)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+2)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 2→CentroidBlock m) (B : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (ab : ∀ i,A i≠B) (af : ∀ i j,A i≠F j) (bf : ∀ j,B≠F j)
    (am : ∀ i,A i∈centroidBlocks C) (bm : B∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (ret : CentroidBlock m→Fin (k+1)) (ra : ∀ i,ret (A i)=0)
    (rb : ret B=0) (rf : ∀ i,ret (F i)=i.succ)
    (cover : ∀ Z∈centroidBlocks C,(∀ i,Z≠A i)→Z≠B→∃ j,F j=Z)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (wA : Nat→Fin 2→R) (wB : Nat→R) (wA0 : ∀ t i,0≤wA t i) (wB0 : ∀ t,0≤wB t)
    (wAl : ∀ i,RealConverges (fun t=>wA t i) 0) (wBl : RealConverges wB 0)
    (va : Fin 2→Fin (n+2)→R) (vb : Fin (n+2)→R) (vf : Fin k→Fin (n+2)→R)
    (ma : ∀ i,coordSize (va i)=1) (mb : coordSize vb=1)
    (oppA : ∃ p q:R,0<p ∧ 0<q ∧ ∀ j,p*va 0 j+q*va 1 j=0)
    (cross0 : ∀ i,dot (va i) vb≤0)
    (aOff : dot (va 0) (va 1)≤0)
    (hvA : ∀ i j,RealConverges (fun t=>wA t i*centroidCodeScaled X T t (A i) j) (va i j))
    (hvB : ∀ j,RealConverges (fun t=>wB t*centroidCodeScaled X T t B j) (vb j))
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (vf i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((k+1:Nat):R)*((k+1:Nat):R)-((k+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  let Lr := centroid_row_labels (centroidBlocks C)
  have len : Lr.length=n := (centroid_row_labels_count C).trans rank
  let p : Fin n→Fin Lr.length := Fin.cast len.symm
  let o := fun i : Fin n=>(Lr.get (p i)).1
  have om i : o i∈centroidBlocks C := (centroid_row_labels_mem_iff _ _).mp (Lr.get_mem (p i))
  let z := centroidCodeScaled X T
  let s := fun t=>(1:R)/T t
  have s0 t : 0≤s t := le_of_lt (inverse_positive_of_positive _ (ht t))
  have sl : RealConverges s 0 := inverse_diverging_scale_vanishes T ht hT
  obtain ⟨e,Sa,Ga,Sa0,Ga0,_,el,J,HE⟩ :=
    actual_centroid_frame_projection_setup C hfull reg ho X hX T K hT ht hk0 cap
  let e0 := fun i j=>Classical.choose (el (p i) j)
  have e0l i j : RealConverges (fun t=>e t (p i) j) (e0 i j) := Classical.choose_spec (el (p i) j)
  obtain ⟨I,HI⟩ := all_singular_centroid_cross_cap C hfull reg ho X hX T K cap
  have cross t (ti : I≤t) B (bm : B∈centroidBlocks C) D (dm : D∈centroidBlocks C) (ne : B≠D) :
      dot (z t B) (z t D)≤K := HI t ti B bm D dm ne
  have polar (D : Fin 2→CentroidBlock m) (dm : ∀ i,D i∈centroidBlocks C)
      (df : ∀ i j,D i≠F j) (w : Nat→Fin 2→R) (w0 : ∀ t i,0≤w t i)
      (wl : ∀ i,RealConverges (fun t=>w t i) 0) (v : Fin 2→Fin (n+2)→R)
      (hv : ∀ i j,RealConverges (fun t=>w t i*z t (D i) j) (v i j)) i j : dot (v i) (vf j)≤0 := by
    have E := limit_dot _ _ _ _ (hv i) (hvF j)
    have K0 := limit_mul _ _ _ _ (wl i) (limit_const K)
    rw [AwgnFieldToolkit.zero_mul] at K0
    apply limit_preserves_le _ _ _ _ E K0
    refine ⟨I,fun t nt=>?_⟩
    rw [dot_scale_left_real]
    exact AwgnFieldToolkit.mul_le_mul_of_nonneg_left
      (cross t nt (D i) (dm i) (F j) (fm j) (df i j)) (w0 t i)
  have profF j : RealConverges (fun t=>centroidRawProfile (z t (F j))) (1+coordSize (vf j)) :=
    limit_add _ _ _ _ (limit_const 1) (coord_size_general_limit _ _ (hvF j))
  obtain ⟨M,Mp,Bnd,HB⟩ := uniform_finite_boxes (fun M t j=>centroidRawProfile (z t (F j))≤M)
    (fun B C t i e h=>AwgnFieldToolkit.le_trans h e)
    (fun i=>by obtain ⟨M,mp,N,H⟩ := eventual_bound _ _ (profF i); exact ⟨M,mp,N,fun t nt=>(H t nt).2⟩)
  have SW (D : Fin 2→CentroidBlock m) (w : Nat→Fin 2→R)
      (w0 : ∀ t i,0≤w t i) (wl : ∀ i,RealConverges (fun t=>w t i) 0)
      (v : Fin 2→Fin (n+2)→R) (ms : ∀ i,coordSize (v i)=1)
      (hv : ∀ i j,RealConverges (fun t=>w t i*z t (D i) j) (v i j)) i : ∃ JW,∀ t,JW≤t→0<w t i := by
    let zA := fun t j=>z t (D j)
    have WN := weighted_site_profile_limit zA (fun t=>w t i) 0 (v i) i (fun t=>w0 t i) (wl i) (hv i)
    rw [AwgnFieldToolkit.zero_add,ms i] at WN
    obtain ⟨J,H⟩ := WN (1/2) (by grind)
    refine ⟨J,fun t nt=>?_⟩
    have pos := (H t nt).2
    have P := w0 t i
    by_cases E : 0<w t i
    · exact E
    · have Z : w t i=0 := by grind only
      change 1-w t i*siteProfile (zA t) i<1/2 at pos
      rw [Z,AwgnFieldToolkit.zero_mul] at pos
      grind only
  obtain ⟨JA,HA⟩ := general_finite_common_tail (fun t i=>0<wA t i) (SW A wA wA0 wAl va ma hvA)
  obtain ⟨JB,HB'⟩ := SW (fun _=>B) (fun t _=>wB t) (fun t _=>wB0 t) (fun _=>wBl)
    (fun _=>vb) (fun _=>mb) (fun _=>hvB) 0
  let τ := fun t=>t+(J+I+Bnd+JA+JB)
  let W := fun t i=>e (τ t) (p i)
  have HE' t := HE (τ t) (by dsimp [τ];omega)
  have Wi t : CoordinateIndependent (W t) :=
    independent_rows_cast len.symm _ (HE' t).2.2.2.2.2.2.2
  have rot t i j : axisDefect (W t) i j=axisDefect (e (τ t)) (p i) (p j) := by
    by_cases ne : i=j
    · subst j; simp [axisDefect,W]
    · have P : p i≠p j := fun e=>ne (Fin.ext (congrArg (fun i : Fin Lr.length=>i.val) e))
      simp [axisDefect,W,ne,P]
  let Q := Sa*(K+1)
  let H := Ga*(K+1)
  have Q0 : 0≤Q := mul_nonneg (le_of_lt Sa0) (by grind)
  have H0 : 0≤H := mul_nonneg (le_of_lt Ga0) (by grind)
  have sc t : s t*T t=1 := AwgnFieldToolkit.div_mul_cancel (by have H:=ht t;grind)
  have E1 t c : c/T t=c*s t := by dsimp [s];grind only
  have E2 t c : c/(T t*T t)=c*(s t*s t) := by
    have H : c/(T t*T t)*(T t*T t)=c :=
      AwgnFieldToolkit.div_mul_cancel (by have H:=AwgnFieldToolkit.mul_pos (ht t) (ht t);grind)
    have I := sc t
    have Eq : (c/(T t*T t)-c*(s t*s t))*(T t*T t)=0 := by grind only
    have P := congrArg (fun u : R=>u*(s t*s t)) Eq
    grind only
  have tail (g : Nat→R) (a : R) (l : RealConverges g a) : RealConverges (fun t=>g (τ t)) a :=
    convergence_after_common_tail _ _ l (J+I+Bnd+JA+JB)
  have low := weighted_degenerate_three_with_owner_frame C hfull reg ho (fun t=>X (τ t))
    (fun i j=>tail _ _ (hX i j)) (fun t=>T (τ t)) W Wi o A B F ab af bf am bm fm ret ra rb rf
    e0 (fun i j=>tail _ _ (e0l i j)) (fun t=>s (τ t)) M K Sa Ga H Q
    (fun t=>s0 (τ t)) (le_of_lt Sa0) (le_of_lt Ga0) H0 Q0 (le_of_lt Mp)
    (tail _ _ sl) hk0 (by
      have P := AwgnFieldToolkit.le_of_lt Sa0
      have C := AwgnFieldToolkit.mul_nonneg P (show 0≤K+1 by grind)
      dsimp [Q];grind only)
    (fun t=>wA (τ t)) (fun t=>wB (τ t))
    (fun t=>HA (τ t) (by dsimp [τ];omega)) (fun t=>HB' (τ t) (by dsimp [τ];omega))
    (fun i=>tail _ _ (wAl i)) (tail _ _ wBl) va vb vf ma mb oppA cross0 aOff
    (polar A am af wA wA0 wAl va hvA)
    (polar (fun _=>B) (fun _=>bm) (fun _=>bf) (fun t _=>wB t) (fun t _=>wB0 t)
      (fun _=>wBl) (fun _=>vb) (fun _=>hvB) 0) φ φ0 φ1
    (fun i j=>tail _ _ (hvA i j)) (fun j=>tail _ _ (hvB j)) (fun i j=>tail _ _ (hvF i j))
    (fun i=>tail _ _ (normalized_row_owner_profile_vanishes C X hX T ht hT (F i) (fm i)))
    (fun i=>tail _ _ (normalized_row_owner_profile_vanishes C X hX T ht hT (A i) (am i)))
    (tail _ _ (normalized_row_owner_profile_vanishes C X hX T ht hT B bm))
    (fun i=>tail _ _ (normalized_row_owner_profile_vanishes C X hX T ht hT (o i) (om i)))
    (fun t j ja jb=>by obtain ⟨i,E⟩ := cover (o j) (om j) ja jb; rw [←E]; exact HB (τ t) (by dsimp [τ];omega) i)
    (fun t i=>cross (τ t) (by dsimp [τ];omega) (A i) (am i) B bm (ab i))
    (fun t i j=>cross (τ t) (by dsimp [τ];omega) (A i) (am i) (F j) (fm j) (af i j))
    (fun t j=>cross (τ t) (by dsimp [τ];omega) B bm (F j) (fm j) (bf j))
    (fun t i j ne=>by
      rw [rot]
      have P := (HE' t).2.2.1 (p i) (p j) ne
      rwa [E2] at P)
    (fun t j Z zm ne=>by
      have P := (HE' t).2.1 (p j) Z zm ne
      rwa [E1] at P)
    (fun t i j=>by
      rw [rot]
      have P := (HE' t).2.2.2.2.2.1 (p i) (p j)
      rw [E2] at P
      have eqH : Ga*(s (τ t)*s (τ t))*(K+1)=H*(s (τ t)*s (τ t)) := by dsimp [H];grind only
      rwa [eqH] at P)
    (fun t j Z zm=>by
      have P := (HE' t).2.2.2.2.2.2.1 (p j) Z zm
      rw [E1] at P
      have eqQ : Sa*s (τ t)*(K+1)=Q*s (τ t) := by dsimp [Q];grind only
      rwa [eqQ] at P)
    (fun t=>by
      have P := (HE' t).2.2.2.2.1
      rw [E2] at P
      have C := cast_fin_sum len.symm (fun i=>centroidRawProfile (z (τ t) (Lr.get i).1)*centroidRawProfile (z (τ t) (Lr.get i).1))
      change finSum (fun i=>centroidRawProfile (z (τ t) (o i))*centroidRawProfile (z (τ t) (o i)))=_ at C
      change (H*(s (τ t)*s (τ t)))*finSum (fun i=>centroidRawProfile (z (τ t) (o i))*centroidRawProfile (z (τ t) (o i)))≤1/2
      rw [C]
      have eqH : Ga*(s (τ t)*s (τ t))*(K+1)=H*(s (τ t)*s (τ t)) := by dsimp [H];grind only
      rwa [eqH] at P)
  intro ε he
  obtain ⟨N,hN⟩ := low ε he
  refine ⟨N+(J+I+Bnd+JA+JB),fun t nt=>?_⟩
  have P := hN (t-(J+I+Bnd+JA+JB)) (by omega)
  have E : τ (t-(J+I+Bnd+JA+JB))=t := by dsimp [τ];omega
  rwa [E] at P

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
