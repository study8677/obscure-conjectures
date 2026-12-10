import AWGNGeneralMacroEdges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)

theorem general_four_ray_edges_lower {d f : Nat}
    (x y : Nat→Fin (4+f)→Fin d→R) (T : Nat→R) (α β : Nat→Fin 2→R)
    (hα : ∀ t i,0≤α t i) (hβ : ∀ t i,0≤β t i)
    (mα : ∀ t,finSum (α t)=1) (mβ : ∀ t,finSum (β t)=1)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let A := fun t=>groupedA (a:=2) (b:=2) (f:=f) (X t) (α t)
    let B := fun t=>groupedB (a:=2) (b:=2) (f:=f) (X t) (β t)
    let Z := fun t r=>X t (triF (a:=2) (b:=2) r)
    RealConverges (fun t=>dot (A t) (B t)) 0→
    (∀ r,RealConverges (fun t=>dot (A t) (Z t r)) 0)→
    (∀ r,RealConverges (fun t=>dot (B t) (Z t r)) 0)→
    (∀ r s,RealConverges (fun t=>dot (Z t r) (Z t s)) 0)→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+2:Nat):R)*((f+2:Nat):R)-((f+2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X A B Z ab az bz zz
  let source (i : Fin (f+2)) : Fin 2→Fin (4+f) :=
    Fin.cases (triA (b:=2) (f:=f)) (fun j=>Fin.cases (triB (a:=2) (f:=f))
      (fun r _=>triF (a:=2) (b:=2) r) j) i
  let ret : Fin (4+f)→Fin (f+2) :=
    Fin.addCases (motive:=fun _=>Fin (f+2))
      (Fin.addCases (motive:=fun _=>Fin (f+2)) (fun _ : Fin 2=>0) (fun _ : Fin 2=>Fin.succ 0))
      (fun r=>r.succ.succ)
  have rt i r : ret (source i r)=i := by
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [source,ret,triA]
    · refine Fin.cases ?_ (fun s=>?_) j
      · have E : source (0:Fin (f+1)).succ r=triB (a:=2) (b:=2) (f:=f) r := rfl
        rw [E]
        simp only [ret,triB,Fin.addCases_left,Fin.addCases_right]
      · simp [source,ret,triF]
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
  let C := fun t (i : Fin (f+2))=>coordinates (fun r=>X t (source i r)) (w t i)
  have ca t : C t 0=A t := rfl
  have cb t : C t (0:Fin (f+1)).succ=B t := rfl
  have cz t r : C t r.succ.succ=Z t r := by
    funext j
    change finSum (fun _ : Fin 2=>(1:R)/2*Z t r j)=Z t r j
    rw [finite_two_mass_identity]
    grind
  apply general_macro_edges_lower (b:=2) (by decide) x y T source ret rt w h0 hm φ hφ0 hφ1
  intro i j ne
  change RealConverges (fun t=>dot (C t i) (C t j)) 0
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
