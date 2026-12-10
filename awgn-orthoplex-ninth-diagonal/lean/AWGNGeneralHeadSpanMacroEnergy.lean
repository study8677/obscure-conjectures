import AWGNBalancedMacroByHeadSpan
import AWGNPhysicalOppositeTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1200000 in
theorem balanced_macro_energy_general_head_span {m f d n h : Nat}
    {V : Fin m→Fin (f+(d+2))→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (f+(d+2))→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin (h+1)→CentroidBlock m) (F : Fin n→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (n+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (α : Nat→Fin (h+1)→R) (α0 : ∀ t i,0≤α t i) (α1 : ∀ t,finSum (α t)=1)
    (J : FixedOrthogonalMap (f+(d+2)))
    (W : Nat→Fin f→Fin (f+(d+2))→R)
    (W0 : Fin f→Fin (f+(d+2))→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (WZ : ∀ q : Fin (f+(d+2))→R,(∀ i,dot (W0 i) q=0)→∀ i,q (Fin.castAdd (d+2) i)=0)
    (P p : Nat→Fin (f+(d+2))→R) (Y : Nat→Fin n→Fin (f+(d+2))→R)
    (e : Fin (f+(d+2))→R) (z : Fin n→Fin (f+(d+2))→R)
    (he : ∀ j,RealConverges (fun t=>p t j) (e j)) (ep : 0<dot e e)
    (perp : ∀ t,dot (p t) (P t)=0) (zf : ∀ i,dot e (z i)=0)
    (PA : ∀ t i,dot (W t i) (P t)=0)
    (eh : ∀ i : Fin f,e (Fin.castAdd (d+2) i)=0)
    (zh : ∀ j (i : Fin f),z j (Fin.castAdd (d+2) i)=0)
    (hY : ∀ i j,RealConverges (fun t=>Y t i j) (z i j))
    (hF : ∀ i j,RealConverges (fun t=>J.run (centroidCodeScaled X T t (F i)) j) (z i j))
    (a b : Nat→R) (K : R) (ha : RealConverges a 0) (hb : RealConverges b 0)
    (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let U := fun t=>coordinates (fun j=>centroidCodeScaled X T t (A j)) (α t)
    (∀ t i,dot (U t) (centroidCodeScaled X T t (F i))≤K) →
    (∀ t i,realAbs (dot (U t) (centroidCodeScaled X T t (F i))-dot (P t) (Y t i))≤
       a t*(K-dot (U t) (centroidCodeScaled X T t (F i)))+b t) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((n-d:Nat):R)*((n-d:Nat):R)-((n-d:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro U cap err
  apply eventual_lower_via_subsequence
  intro σ hσ
  have L (g : Nat→R) (l : R) (hl : RealConverges g l) := limit_along_strict_steps g l hl σ hσ
  let G := fun t i=>centroidCodeScaled X T t (F i)
  have sc t i : dot (J.run (U t)) (J.run (G t i))=dot (U t) (G t i) := J.dot_preserve _ _
  obtain ⟨τ,hτ,E,ct,dup,ne,v,lim,mass⟩ :=
    balanced_macro_selection_with_fixed_head_span (fun t=>W (σ t)) W0 (fun i j=>L _ _ (WL i j)) WZ
      (fun t=>P (σ t)) (fun t=>p (σ t)) (fun t=>J.run (U (σ t)))
      (fun t=>Y (σ t)) (fun t i=>J.run (G (σ t) i)) e z (fun j=>L _ _ (he j)) ep
      (fun t=>perp (σ t)) zf (fun t=>PA (σ t)) eh zh (fun i j=>L _ _ (hY i j))
      (fun i j=>L _ _ (hF i j)) (fun t=>a (σ t)) (fun t=>b (σ t)) K (L _ _ ha) (L _ _ hb)
      (fun t=>a0 (σ t)) (fun t=>b0 (σ t)) (fun t i=>by rw [sc];exact cap (σ t) i)
      (fun t i=>by rw [sc];exact err (σ t) i)
  let src : Fin (n+1)→Fin (h+1)→CentroidBlock m := Fin.cases A (fun i _=>F i)
  have ret (i : Fin (n+1)) (j : Fin (h+1)) : r (src i j)=i := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact ra j
    · exact rf i
  have mem (i : Fin (n+1)) (j : Fin (h+1)) : src i j∈centroidBlocks C := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact am j
    · exact fm i
  let u : Nat→Fin (n+1)→Fin (h+1)→R := fun t=>Fin.cases (α t) (fun _=>fun j=>if j=0 then 1 else 0)
  have u0 t (i : Fin (n+1)) (j : Fin (h+1)) : 0≤u t i j := by
    refine Fin.cases (α0 t j) (fun _=>?_) i
    change 0≤ (if j=0 then (1:R) else 0)
    split <;> grind only
  have sz (i : Fin h) : i.succ ≠ (0 : Fin (h+1)) := by
    intro e
    have J := congrArg (fun j : Fin (h+1)=>j.val) e
    simp at J
  have u1 t (i : Fin (n+1)) : finSum (u t i)=1 := by
    refine Fin.cases (α1 t) (fun _=>?_) i
    change finSum (fun j : Fin (h+1)=>if j=0 then (1:R) else 0)=1
    rw [AwgnFieldProjection.finSum_succ]
    simp only [sz,ite_false,ite_true,AwgnFieldToolkit.add_zero,AwgnFieldProjection.finSum_zero]
  have cmp t (i : Fin (n+1)) :
      coordinates (fun j=>centroidCodeScaled X T t (src i j)) (u t i)=Fin.cases (U t) (G t) i := by
    refine Fin.cases rfl (fun i=>?_) i
    funext l
    change finSum (fun j : Fin (h+1)=>(if j=0 then (1:R) else 0)*G t i l)=G t i l
    rw [AwgnFieldProjection.finSum_succ]
    simp only [sz,ite_false,ite_true,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul,AwgnFieldProjection.finSum_zero]
  have card : 4*(((n-d:Nat):R)*((n-d:Nat):R)-((n-d:Nat):R))≤8*(E.length:R) := by
    generalize hk : n-d=k at ct ⊢
    cases k with
    | zero =>
      have H := nat_real_nonnegative E.length
      change (4:R)*(0*0-0)≤8*(E.length:R)
      have J := AwgnFieldToolkit.mul_nonneg (show (0:R)≤8 by grind) H
      grind only
    | succ k =>
      have J := nat_real_le ct
      rw [Nat.add_sub_cancel] at J
      rw [natr_mul,natr_mul,natr_add] at J
      have E' : ((k+1:Nat):R)=((k:Nat):R)+1 := by exact natr_add k 1
      rw [E'] 
      have J' := AwgnFieldToolkit.mul_le_mul_of_nonneg_left J (show (0:R)≤4 by grind)
      grind only
  refine ⟨τ,?_⟩
  apply selected_weighted_macro_pairs_lower (by omega : 0<h+1) C full reg ho
    (fun t=>X (σ (τ t)))
    (fun i j=>limit_along_strict_steps _ _ (L _ _ (hX i j)) τ hτ)
    (fun t=>T (σ (τ t))) src r ret mem (fun t=>u (σ (τ t))) (fun t=>u0 (σ (τ t))) (fun t=>u1 (σ (τ t)))
    E dup ne card v mass φ φ0 φ1
  dsimp only
  intro x hx
  have H := lim x hx
  have Eq t (i : Fin (n+1)) :
      Fin.cases (J.run (U t)) (fun j=>J.run (G t j)) i=J.run (Fin.cases (U t) (G t) i) :=
    Fin.cases rfl (fun _=>rfl) i
  have eq : (fun t=>dot
      (Fin.cases (J.run (U (σ (τ t)))) (fun j=>J.run (G (σ (τ t)) j)) x.1)
      (Fin.cases (J.run (U (σ (τ t)))) (fun j=>J.run (G (σ (τ t)) j)) x.2)) =
      (fun t=>dot
        (coordinates (fun j=>centroidCodeScaled X T (σ (τ t)) (src x.1 j)) (u (σ (τ t)) x.1))
        (coordinates (fun j=>centroidCodeScaled X T (σ (τ t)) (src x.2 j)) (u (σ (τ t)) x.2))) := by
    funext t
    rw [Eq,Eq,J.dot_preserve,cmp,cmp]
  rwa [eq] at H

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
