import AWGNWeightedMacroEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks)

theorem weighted_four_macro_energy {m d f : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A B : Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (ret : CentroidBlock m→Fin (f+2))
    (ra : ∀ i,ret (A i)=0) (rb : ∀ i,ret (B i)=(0:Fin (f+1)).succ)
    (rf : ∀ i,ret (F i)=i.succ.succ)
    (α β : Nat→Fin 2→R)
    (hα : ∀ t i,0≤α t i) (hβ : ∀ t i,0≤β t i)
    (mα : ∀ t,finSum (α t)=1) (mβ : ∀ t,finSum (β t)=1)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let zs := centroidCodeScaled X T
    let Az := fun t=>coordinates (fun i=>zs t (A i)) (α t)
    let Bz := fun t=>coordinates (fun i=>zs t (B i)) (β t)
    let Z := fun t r=>zs t (F r)
    RealConverges (fun t=>dot (Az t) (Bz t)) 0→
    (∀ r,RealConverges (fun t=>dot (Az t) (Z t r)) 0)→
    (∀ r,RealConverges (fun t=>dot (Bz t) (Z t r)) 0)→
    (∀ r s,RealConverges (fun t=>dot (Z t r) (Z t s)) 0)→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+2:Nat):R)*((f+2:Nat):R)-((f+2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro zs Az Bz Z ab az bz zz
  let source (i : Fin (f+2)) : Fin 2→CentroidBlock m :=
    Fin.cases A (fun j=>Fin.cases B (fun r _=>F r) j) i
  have rt i j : ret (source i j)=i := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact ra j
    · refine Fin.cases ?_ (fun i=>?_) i
      · exact rb j
      · exact rf i
  have sm i j : source i j∈centroidBlocks C := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact am j
    · refine Fin.cases ?_ (fun i=>?_) i
      · exact bm j
      · exact fm i
  let w (t : Nat) (i : Fin (f+2)) : Fin 2→R :=
    Fin.cases (α t) (fun j=>Fin.cases (β t) (fun _ _=>1/2) j) i
  have h0 t i r : 0≤w t i r := by
    refine Fin.cases (hα t r) (fun j=>?_) i
    refine Fin.cases (hβ t r) (fun _=>?_) j
    change 0≤(1:R)/2
    grind
  have hm t i : finSum (w t i)=1 := by
    refine Fin.cases (mα t) (fun j=>?_) i
    refine Fin.cases (mβ t) (fun _=>?_) j
    change finSum (fun _ : Fin 2=>(1:R)/2)=1
    rw [finite_two_mass_identity]
    grind
  let U := fun t (i : Fin (f+2))=>coordinates (fun r=>zs t (source i r)) (w t i)
  have ca t : U t 0=Az t := rfl
  have cb t : U t (0:Fin (f+1)).succ=Bz t := rfl
  have cz t r : U t r.succ.succ=Z t r := by
    funext j
    change finSum (fun _ : Fin 2=>(1:R)/2*Z t r j)=Z t r j
    rw [finite_two_mass_identity]
    grind
  apply weighted_macro_pairs_lower (a:=2) (by decide) C hfull reg ho X hX T source ret rt sm w h0 hm
    (fun _ _=>0) (fun _ _ _=>AwgnFieldToolkit.le_refl) φ hφ0 hφ1
  intro i j ne
  change RealConverges (fun t=>dot (U t i) (U t j)) 0
  refine Fin.cases (fun ne=>?_) (fun r ne=>?_) i ne
  · refine Fin.cases (fun E=>False.elim (E rfl)) (fun p _=>?_) j ne
    refine Fin.cases ?_ (fun q=>?_) p
    · simpa only [ca,cb] using ab
    · simpa only [ca,cz] using az q
  · refine Fin.cases (fun _=>?_) (fun s ne=>?_) j ne
    · refine Fin.cases ?_ (fun q=>?_) r
      · simpa only [ca,cb,dot_comm] using ab
      · simpa only [ca,cz,dot_comm] using az q
    · refine Fin.cases (fun ne=>?_) (fun p _=>?_) r ne
      · refine Fin.cases (fun E=>False.elim (E rfl)) (fun q _=>?_) s ne
        simpa only [cb,cz] using bz q
      · refine Fin.cases ?_ (fun q=>?_) s
        · simpa only [cb,cz,dot_comm] using bz p
        · simpa only [cz] using zz p q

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
