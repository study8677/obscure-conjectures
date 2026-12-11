import AWGNTwoHeadGuardCircuitUnconditionalSplit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 27000000 in
theorem two_head_guard_circuit_single_absorber_of_spans {a b f n : Nat}
    (X : Fin 2→Fin n→R) (D : Fin b→Fin n→R) (Y : Fin f→Fin n→R)
    (gX : Fin 2→R) (DI : CoordinateIndependent D)
    (span : ∀ i,gX i=0→∃ w:Fin b→R,(∀ k,0≤w k) ∧ X i=(fun j=> -(coordinates D w j)))
    (nz : ∀ i,gX i=0→∃ j,X i j≠0)
    (I : Fin (a+1)→Fin (2+(b+f))) (Ii : Function.Injective I)
    (c : Fin (a+1)→R) (cp : ∀ i,0<c i) :
    let V : Fin (2+(b+f))→Fin n→R := Fin.addCases X (Fin.addCases D Y)
    let g : Fin (2+(b+f))→R := Fin.addCases gX (Fin.addCases (fun _ : Fin b=>0) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    ∃ (i : Fin 2) (r : Fin b→R),gX i=0 ∧ (∀ k,0≤r k) ∧ (∃ k,0<r k) ∧
      X i=(fun j=> -(coordinates D r j)) ∧
      (∀ k,0<r k→∀ j,j≠i→dot (D k) (X j)=0) ∧
      (∀ k,0<r k→∀ j,dot (D k) (Y j)=0) ∧
      (∀ k j,0<r k→r j=0→dot (D k) (D j)=0) := by
  intro V g Iz cz bas ort
  classical
  let H (j : Fin 2) := Fin.castAdd (b+f) j
  let G (j : Fin b) := Fin.natAdd 2 (Fin.castAdd f j)
  let F (j : Fin f) := Fin.natAdd 2 (Fin.natAdd b j)
  let w := extendRegularWeight I c
  obtain ⟨w0,zF,mx,head,mass,wo,wb⟩ := two_head_guard_circuit_unconditional_weight_split X D Y gX DI I Ii c cp Iz cz bas ort
  change 0<w (H 0) ∨ 0<w (H 1) at head
  let u := fun k=>w (G k)
  have vx j : V (H j)=X j := by simp only [V,H,Fin.addCases_left]
  have vd j : V (G j)=D j := by simp only [V,G,Fin.addCases_right,Fin.addCases_left]
  have vf j : V (F j)=Y j := by simp only [V,F,Fin.addCases_right]
  have impossible (ac : 0<w (H 0)) (bc : 0<w (H 1)) : False := by
    have bi {b' : Nat} (d : Fin b'→Fin b) (di : Function.Injective d) (dp : ∀ k,0<u (d k)) :
        CoordinateIndependent (Fin.cases (X 1) (fun k=>D (d k))) := by
      let p : Fin (b'+1)→Fin (2+(b+f)) := Fin.cases (H 1) (fun k=>G (d k))
      have eq : (fun k=>V (p k))=Fin.cases (X 1) (fun k=>D (d k)) := by
        funext k
        exact Fin.cases (motive:=fun k=>V (p k)=Fin.cases (X 1) (fun k=>D (d k)) k) (vx _) (fun k=>vd _) k
      rw [←eq]
      apply wb p
      · intro i j h
        have eh := congrArg (fun k : Fin (2+(b+f))=>k.val) h
        revert eh
        refine Fin.cases (motive:=fun i=>(p i).val=(p j).val→i=j) ?_ ?_ i
        · refine Fin.cases (motive:=fun j=>(p 0).val=(p j).val→0=j) (fun _=>rfl) ?_ j
          intro k e
          change 1=2+(d k).val at e
          omega
        · intro k
          refine Fin.cases (motive:=fun j=>(p k.succ).val=(p j).val→k.succ=j) ?_ ?_ j
          · intro e
            change 2+(d k).val=1 at e
            omega
          · intro l e
            change 2+(d k).val=2+(d l).val at e
            exact congrArg Fin.succ (di (Fin.ext (by omega)))
      · exact fun k=>Fin.cases (motive:=fun k=>0<w (p k)) bc (fun k=>dp k) k
      · exact ac
      · intro k
        refine Fin.cases (motive:=fun k=>p k≠H 0) ?_ ?_ k
        · intro h
          have e := congrArg (fun k : Fin (2+(b+f))=>k.val) h
          change 1=0 at e
          omega
        · intro k h
          have e := congrArg (fun k : Fin (2+(b+f))=>k.val) h
          change 2+(d k).val=0 at e
          omega
    obtain ⟨α,α0,αL⟩ := span 0 (mx _ ac)
    obtain ⟨β,β0,βL⟩ := span 1 (mx _ bc)
    let wα := w (H 0)
    let wβ := w (H 1)
    have coeff0 p : coordinates D (fun k=>u k-(wα*α k+wβ*β k)) p=0 := by
      unfold coordinates
      have fact : (fun k=> (u k-(wα*α k+wβ*β k))*D k p)=
        (fun k=>u k*D k p-(wα*(α k*D k p)+wβ*(β k*D k p))) := by
        funext k;grind only
      rw [fact,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_add,
        AwgnFieldProjection.finSum_scale,AwgnFieldProjection.finSum_scale]
      have M := mass p
      change wα*X 0 p+wβ*X 1 p+coordinates D u p=0 at M
      rw [congrFun αL p,congrFun βL p] at M
      change wα*(-finSum (fun k=>α k*D k p))+wβ*(-finSum (fun k=>β k*D k p))+
        finSum (fun k=>u k*D k p)=0 at M
      grind only
    have coeff k : u k=wα*α k+wβ*β k := by
      have h := DI _ coeff0 k
      grind only
    obtain ⟨g,e,ge,gp,d,l,di,li,dp,lz,sep,eq⟩ := finite_guard_support_partition D β β0
      (by
        apply Classical.byContradiction
        intro no
        have βz : β=(fun _=>0) := funext (fun k=>by have H:=β0 k;have h:=fun p=>no ⟨k,p⟩;grind only)
        obtain ⟨k,ne⟩ := nz 1 (mx _ bc)
        have zz := congrFun βL k
        rw [βz] at zz
        simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] at zz
        exact ne (by grind only))
    have ud k : 0<u (d k) := by
      have e := coeff (d k)
      have p := AwgnFieldToolkit.mul_pos bc (dp k)
      have q := AwgnFieldToolkit.mul_nonneg (le_of_lt ac) (α0 (d k))
      change 0<wβ*β (d k) at p
      change 0≤wα*α (d k) at q
      grind only
    have BI := bi d di ud
    let V0 : Fin (g+1)→Fin n→R := Fin.cases (X 1) (fun k=>D (d k))
    let c0 : Fin (g+1)→R := Fin.cases 1 (fun k=>β (d k))
    have cl : coordinates V0 c0=(fun _=>0) := by
      funext p
      have eq' := congrFun eq p
      have rep := congrFun βL p
      change X 1 p=-(coordinates D β p) at rep
      rw [eq'] at rep
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ]
      simp only [V0,c0,Fin.cases_zero,Fin.cases_succ,Lean.Grind.Semiring.one_mul]
      change X 1 p+coordinates (fun k=>D (d k)) (fun k=>β (d k)) p=0
      grind only
    have bad : c0 0=0 := BI c0 (fun p=>congrFun cl p) 0
    change (1:R)=0 at bad
    grind only
  have close (i j : Fin 2) (ij : i≠j) (hp : 0<w (H i)) (hj : w (H j)=0)
      (eq : ∀ t,w (H i)*X i t+coordinates D u t=0) : ∃ (i : Fin 2) (r : Fin b→R),gX i=0 ∧
        (∀ k,0≤r k) ∧ (∃ k,0<r k) ∧ X i=(fun j=> -(coordinates D r j)) ∧
        (∀ k,0<r k→∀ j,j≠i→dot (D k) (X j)=0) ∧
        (∀ k,0<r k→∀ j,dot (D k) (Y j)=0) ∧
        (∀ k j,0<r k→r j=0→dot (D k) (D j)=0) := by
    let q := (1:R)/w (H i)
    have qp : 0<q := inverse_positive_of_positive _ hp
    let r := fun k=>q*u k
    have sign k : 0<r k↔0<u k := by
      change 0<q*u k↔0<u k
      constructor
      · intro p
        have q0 := w0 (G k)
        change 0≤u k at q0
        by_cases h:u k=0
        · rw [h,AwgnFieldToolkit.mul_zero] at p
          grind only
        · grind only
      · exact AwgnFieldToolkit.mul_pos qp
    have zero k : r k=0→u k=0 := by
      intro r0
      have q0 := w0 (G k)
      change 0≤u k at q0
      by_cases eq : u k=0
      · exact eq
      · have p := (sign k).2 (by grind only)
        rw [r0] at p
        grind only
    have rep : X i=(fun j=> -(coordinates D r j)) := by
      funext t
      have L := congrArg (fun x:R=>q*x) (eq t)
      have Q : q*w (H i)=1 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show w (H i)≠0 by grind only)
      rw [AwgnFieldProjection.coordinates_scale]
      grind only
    have p k : 0≤r k := AwgnFieldToolkit.mul_nonneg (le_of_lt qp) (w0 (G k))
    have act : ∃ k,0<r k := by
      apply Classical.byContradiction
      intro no
      have rz : r=(fun _=>0) := funext (fun k=>by have P:=p k;have h:=fun hp=>no ⟨k,hp⟩;grind only)
      obtain ⟨t,hn⟩ := nz i (mx _ hp)
      have E := congrFun rep t
      rw [rz] at E
      simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] at E
      exact hn (by grind only)
    have only (k : Fin 2) (ne : k≠i) : k=j := by
      have two : ∀ a : Fin 2,a=0 ∨ a=1 := by decide
      rcases two i with rfl|rfl <;> rcases two j with rfl|rfl <;> rcases two k with rfl|rfl <;>
        first | rfl | exact False.elim (ij rfl) | exact False.elim (ne rfl)
    refine ⟨i,r,mx _ hp,p,act,rep,?_,?_,?_⟩
    · intro k kp t ne
      rw [only t ne]
      have h := wo (G k) (H j) ((sign k).1 kp) hj
      change dot (V (G k)) (V (H j))=0 at h
      rwa [vd,vx] at h
    · intro k kp t
      have h := wo (G k) (F t) ((sign k).1 kp) (zF t)
      change dot (V (G k)) (V (F t))=0 at h
      rwa [vd,vf] at h
    · intro k t kp tz
      have h := wo (G k) (G t) ((sign k).1 kp) (zero t tz)
      change dot (V (G k)) (V (G t))=0 at h
      rwa [vd,vd] at h
  rcases head with p|p
  · have nz' : ¬0<w (H 1) := fun q=>impossible p q
    have e : w (H 1)=0 := by have h:=w0 (H 1);grind only
    exact close 0 1 (by decide) p e (fun t=>by have L:=mass t;change w (H 0)*X 0 t+w (H 1)*X 1 t+coordinates D u t=0 at L;rw [e] at L;grind only)
  · have nz' : ¬0<w (H 0) := fun q=>impossible q p
    have e : w (H 0)=0 := by have h:=w0 (H 0);grind only
    exact close 1 0 (by decide) p e (fun t=>by have L:=mass t;change w (H 0)*X 0 t+w (H 1)*X 1 t+coordinates D u t=0 at L;rw [e] at L;grind only)

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
