import AWGNFullSpanHeavyGeometry
import AWGNSpanningOwnedFrameClosure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum coordinates CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

def spanHeavyAnchor {d k : Nat} (i : Fin (d+1)) : Fin ((d+1)+k) := Fin.castAdd k i
def spanHeavyResidual {d k : Nat} (i : Fin k) : Fin ((d+1)+k) := Fin.natAdd (d+1) i

set_option maxHeartbeats 1800000 in
theorem weighted_full_span_heavy_with_owner_frame {m n k d : Nat}
    {V : Fin m→Fin (n+d)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+d)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (W : Nat→Fin n→Fin (n+d)→R) (hW : ∀ t,CoordinateIndependent (W t))
    (owner : Fin n→CentroidBlock m)
    (A : Fin (d+1)→CentroidBlock m) (F : Fin k→CentroidBlock m) (disj : ∀ i j,A i≠F j)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (W0 : Fin n→Fin (n+d)→R) (hWl : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (s : Nat→R) (K S G H Q M : R)
    (s0 : ∀ t,0≤s t) (sl : RealConverges s 0)
    (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q) (M0 : 0≤M)
    (w : Nat→Fin (d+1)→R) (w0 : ∀ t i,0<w t i) (wl : ∀ i,RealConverges (fun t=>w t i) 0)
    (va : Fin (d+1)→Fin (n+d)→R) (vf : Fin k→Fin (n+d)→R) (ma : ∀ i,0<coordSize (va i))
    (lam : Fin (d+1)→R) (lampos : ∀ i,0<lam i) (lam1 : finSum lam=1)
    (dep : coordinates va lam=fun _=>0)
    (aff : ∀ w : Fin (d+1)→R,finSum w=0→coordinates va w=(fun _=>0)→∀ i,w i=0)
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
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((k+1:Nat):R)*((k+1:Nat):R)-((k+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z prof hvA hvF shrA shrF shrW bnd free upper gsharp xsharp ysharp gcoarse xcoarse ycoarse small
  let zs : Nat→Fin ((d+1)+k)→Fin (n+d)→R := fun t=>Fin.addCases (fun i=>Z t (A i)) (fun i=>Z t (F i))
  let v : Fin ((d+1)+k)→Fin (n+d)→R := Fin.addCases va vf
  let ws : Nat→Fin ((d+1)+k)→R := fun t=>Fin.addCases (w t) (fun _ : Fin k=>(1:R))
  let ps : Nat→Fin ((d+1)+k)→R := fun t=>Fin.addCases (fun i=>prof t (A i)) (fun i=>prof t (F i))
  have al t i : zs t (spanHeavyAnchor i)=Z t (A i) := by simp [zs,spanHeavyAnchor]
  have fl t i : zs t (spanHeavyResidual i)=Z t (F i) := by simp [zs,spanHeavyResidual]
  have av i : v (spanHeavyAnchor i)=va i := by simp [v,spanHeavyAnchor]
  have fv i : v (spanHeavyResidual i)=vf i := by simp [v,spanHeavyResidual]
  have wa t i : ws t (spanHeavyAnchor i)=w t i := by simp [ws,spanHeavyAnchor]
  have wf t i : ws t (spanHeavyResidual i)=1 := by simp [ws,spanHeavyResidual]
  have pa t i : ps t (spanHeavyAnchor i)=prof t (A i) := by simp [ps,spanHeavyAnchor]
  have pf t i : ps t (spanHeavyResidual i)=prof t (F i) := by simp [ps,spanHeavyResidual]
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
    · simpa only [ws,Fin.addCases_left] using le_of_lt (w0 t i)
    · simp only [ws,Fin.addCases_right]; grind
  have zh i j : RealConverges (fun t=>ws t i*zs t i j) (v i j) := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [ws,zs,v,Fin.addCases_left] using hvA i j
    · simpa only [ws,zs,v,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using hvF i j
  have zl i j : RealConverges (fun t=>zs t (spanHeavyResidual i) j) (v (spanHeavyResidual i) j) := by
    simpa only [fl,fv] using hvF i j
  have wnA i : RealConverges (fun t=>w t i*prof t (A i)) (coordSize (va i)) := by
    have Q := weighted_site_profile_limit zs (fun t=>w t i) 0 (va i) (spanHeavyAnchor i)
      (fun t=>le_of_lt (w0 t i)) (wl i) (by simpa only [al] using hvA i)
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
  obtain ⟨J,cJ,no,proj⟩ := canonical_normal_projection_inputs W W0 hW hWl s
    (fun t i=>prof t (owner i)) H Q shrW zs ws v zhw zh ps wn CG CM
  let E := fun t i=>J.run (W t i)
  obtain ⟨U,HU⟩ := normal_head_eventually_trivial E cJ
  let E' := fun t=>E (t+U)
  let hE' := fun t=>fixed_map_preserves_frame_independence J (W (t+U)) (hW (t+U))
  let Z' := fun t i=>J.run (zs (t+U) i)
  let v' := fun i=>J.run (v i)
  have pL i j : RealConverges (fun t=>ws (t+U) i*orthogonalResidual (E' t) (hE' t) (Z' t i) j) (v' i j) :=
    convergence_after_common_tail _ _ (proj i j) U
  let p := fun i (j : Fin d)=>v' (spanHeavyAnchor i) (Fin.natAdd n j)
  have qdep : coordinates p lam=fun _=>0 := by
    have J' := congrArg J.run dep
    rw [fixed_orthogonal_map_coordinates,fixed_orthogonal_map_zero] at J'
    funext j
    have H := congrFun J' (Fin.natAdd n j)
    simpa only [coordinates,p,v',av] using H
  have qaff : CoordinateIndependent (fun i=>Fin.cases (1:R) (p i)) := by
    intro c hc i
    have C0 : finSum c=0 := by have Q := hc 0;simpa only [Fin.cases_zero,Lean.Grind.Semiring.mul_one] using Q
    have Cz : J.run (coordinates va c)=fun _=>0 := by
      rw [fixed_orthogonal_map_coordinates]
      funext j
      refine Fin.addCases (fun i=>?_) (fun i=>?_) j
      · have H : (fun r=>c r*J.run (va r) (Fin.castAdd d i))=fun _=>0 := by
          funext r
          have ee := no (spanHeavyAnchor r) i
          rw [av] at ee
          rw [ee,AwgnFieldToolkit.mul_zero]
        change finSum (fun r=>c r*J.run (va r) (Fin.castAdd d i))=0
        rw [H,AwgnFieldProjection.finSum_zero]
      · have H := hc i.succ
        change finSum (fun r=>c r*J.run (va r) (Fin.natAdd n i))=0
        simpa only [Fin.cases_succ,p,v',av] using H
    have Cz' := Cz.trans (fixed_orthogonal_map_zero J).symm
    exact aff c C0 (orthogonal_map_injective J _ _ Cz') i
  have vf0 i : vf i=fun _=>0 := by
    let x := normalTail (v' (spanHeavyResidual i))
    have xPol a : dot x (p a)≤0 := by
      -- Compare the normal tails; the head coordinates vanish.
      have H : dot (v' (spanHeavyResidual i)) (v' (spanHeavyAnchor a))=dot x (p a) := by
        unfold dot
        rw [AwgnFieldProjection.finSum_partition (m:=n) (k:=d)]
        have E : (fun j : Fin n=>v' (spanHeavyResidual i) (Fin.castAdd d j)*v' (spanHeavyAnchor a) (Fin.castAdd d j))=fun _=>0 := by
          funext j
          have H := no (spanHeavyResidual i) j
          change v' (spanHeavyResidual i) (Fin.castAdd d j)=0 at H
          rw [H,AwgnFieldToolkit.zero_mul]
        rw [E,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
        try rfl
      -- Fixed map preserves the original polar product.
      rw [←H]
      dsimp [v']
      rw [J.dot_preserve,fv,av,dot_comm]
      exact polar a i
    have ez := positive_full_span_polar_zero p lam lampos qdep qaff x xPol
    have ZZ : v' (spanHeavyResidual i)=fun _=>0 := by
      funext j
      refine Fin.addCases (fun l=>no (spanHeavyResidual i) l) (fun l=>congrFun ez l) j
    unfold v' at ZZ
    rw [fv,←fixed_orthogonal_map_zero J] at ZZ
    exact orthogonal_map_injective J _ _ ZZ
  let Ya := fun t (i : Fin (d+1))=>orthogonalResidual (E' t) (hE' t) (Z' t (spanHeavyAnchor i))
  have normY t i j : dot (Ya t i) (E' t j)=0 := by rw [dot_comm];exact orthogonal_residual_spec _ _ _ _
  have tailL i j : RealConverges (fun t=>w (t+U) i*normalTail (Ya t i) j) (p i j) := by
    simpa only [normalTail,Ya,p,wa] using pL (spanHeavyAnchor i) (Fin.natAdd n j)
  obtain ⟨N,V,α,LA,α0,α1,la0,bal,cancel,lb⟩ :=
    full_span_moving_normal_balance E' (fun t=>HU (t+U) (by omega)) Ya normY
      (fun t i=>w (t+U) i) (fun t i=>prof (t+U) (A i)) (fun t=>s (t+U)) Q
      (fun t i=>w0 (t+U) i) (fun _ _=>centroid_raw_profile_nonneg _)
      (fun t=>s0 (t+U)) Q0 p tailL lam lampos lam1 qdep qaff (fun i=>coordSize (va i)) ma
      (fun i=>convergence_after_common_tail _ _ (wnA i) U)
      (fun i=>convergence_after_common_tail _ _ (shrA i) U)
  let shift := fun t=>((t+N)+V)+U
  have sh (f : Nat→R) (a : R) (h : RealConverges f a) : RealConverges (fun t=>f (shift t)) a :=
    convergence_after_common_tail _ _ (convergence_after_common_tail _ _ (convergence_after_common_tail _ _ h U) V) N
  have g' t i : dot (orthogonalResidual (W (shift t)) (hW (shift t))
      (coordinates (fun j=>Z (shift t) (A j)) (α t)))
      (orthogonalResidual (W (shift t)) (hW (shift t)) (Z (shift t) (F i)))=0 := by
    have H := weighted_projection_residual_commute (E' ((t+N)+V)) (hE' ((t+N)+V))
      (fun j=>Z' ((t+N)+V) (spanHeavyAnchor j)) (α t)
    change _=coordinates (Ya ((t+N)+V)) (α t) at H
    rw [cancel] at H
    dsimp [E',Z',E] at H
    simp only [al] at H
    rw [←fixed_orthogonal_map_coordinates,fixed_map_preserves_residual J (W (shift t)) (hW (shift t)),←fixed_orthogonal_map_zero J] at H
    rw [orthogonal_map_injective J _ _ H,dot_comm,AwgnFieldProjection.dot_zero_right]
  have rs' i j : RealConverges (fun t=>dot (Z (shift t) (F i)) (Z (shift t) (F j))) 0 := by
    have P := limit_dot _ _ _ _ (fun a=>sh _ _ (hvF i a)) (fun a=>sh _ _ (hvF j a))
    rw [vf0 j,AwgnFieldProjection.dot_zero_right] at P
    exact P
  have lb' : RealConverges (fun t=>s (shift t)*s (shift t)*(2*(Q*finSum (fun i=>α t i*prof (shift t) (A i))))*LA t) 0 := by
    have E : (fun t=>2*Q*finSum (fun i=>α t i*prof (shift t) (A i))*s (shift t)*s (shift t)*LA t)=
        (fun t=>s (shift t)*s (shift t)*(2*(Q*finSum (fun i=>α t i*prof (shift t) (A i))))*LA t) := by
      funext t;grind only
    rwa [←E]
  have low := spanning_owned_after_geometry (a:=d+1) (by omega) C hfull reg ho (fun t=>X (shift t))
    (fun i j=>sh _ _ (hX i j)) (fun t=>T (shift t))
    (fun t=>W (shift t)) (fun t=>hW (shift t)) owner A F disj am fm r ra rf α LA (fun t=>s (shift t)) M K S G H Q
    (fun t=>s0 (shift t)) (sh _ _ sl) S0 G0 H0 Q0 la0 M0 α0 α1
    φ φ0 φ1 (fun i=>sh _ _ (shrA i)) lb' bal
    (fun t=>bnd (shift t)) (fun t=>free (shift t)) (fun t=>upper (shift t))
    (fun t=>gsharp (shift t)) (fun t=>xsharp (shift t)) (fun t=>ysharp (shift t)) (fun t=>gcoarse (shift t))
    (fun t=>xcoarse (shift t)) (fun t=>ycoarse (shift t)) (fun t=>small (shift t)) g' rs'
  intro ε he
  obtain ⟨J,HJ⟩ := low ε he
  refine ⟨J+(N+V+U),fun t ht=>?_⟩
  have H := HJ (t-(N+V+U)) (by omega)
  have E : shift (t-(N+V+U))=t := by dsimp [shift];omega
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
