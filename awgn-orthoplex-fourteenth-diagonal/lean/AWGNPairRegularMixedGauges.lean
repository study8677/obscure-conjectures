import AWGNEighthNestedPhysicalFrameScores
import AWGNNestedGaugeCalibration

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

def pairRegularSites {b : Nat} {X : Type} (A : Fin 2→X) (B : Fin b→X) : Fin (2+b)→X :=
  Fin.addCases A B

def pairRegularA {b : Nat} (i : Fin 2) : Fin (2+b) := Fin.castAdd b i
def pairRegularB {b : Nat} (i : Fin b) : Fin (2+b) := Fin.natAdd 2 i

@[simp] theorem pairRegular_A {b : Nat} {X : Type} (A : Fin 2→X) (B : Fin b→X) (i : Fin 2) :
    pairRegularSites A B (pairRegularA i)=A i := by simp only [pairRegularSites,pairRegularA,Fin.addCases_left]

@[simp] theorem pairRegular_B {b : Nat} {X : Type} (A : Fin 2→X) (B : Fin b→X) (i : Fin b) :
    pairRegularSites A B (pairRegularB i)=B i := by simp only [pairRegularSites,pairRegularB,Fin.addCases_right]

def pairRegularGroup {b : Nat} : Fin (2+b)→Fin (b+1) :=
  pairRegularSites (fun _=>0) Fin.succ

set_option maxHeartbeats 5800000 in
theorem pair_regular_owned_kernel {b d : Nat}
    (s a : Nat→R) (Z : Nat→Fin (2+b)→Fin d→R) (N u θ : Nat→Fin (2+b)→R)
    (K l h : R) (sp : ∀ t,0<s t) (ap : ∀ t,0<a t) (lp : 0<l) (h0 : 0≤h)
    (up : ∀ t i,0<u t i) (tp : ∀ t i,0<θ t i) (n0 : ∀ t i,0≤N t i)
    (lo : ∀ t i,l*a t*u t i≤θ t i) (hi : ∀ t i,θ t i≤h*a t*u t i)
    (shr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (coA : ∀ i j,NestedPairCoarseGauges s (fun t=>u t (pairRegularA i)) (fun t=>u t (pairRegularA j))
      (fun t=>N t (pairRegularA i)) (fun t=>N t (pairRegularA j)))
    (sh : ∀ i j,pairRegularGroup i≠pairRegularGroup j→NestedDirectedSharpGauges s
      (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (Z t i) (Z t j))) :
    ∀ (i j : Fin (2+b)) (E : Nat→R) (H G : R),0≤H→0≤G→
      (∀ t,realAbs (E t)≤H*(s t*s t)*N t i*N t j) →
      (i≠j→∀ t,realAbs (E t)≤G*(s t*s t)*(K-dot (Z t i) (Z t j))) →
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0 := by
  intro i j E H G H0 G0 c e
  have transfer (i j : Fin (2+b)) (L : RealConverges (fun t=>realAbs (E t)*(u t j/s t)/(u t i/s t)) 0) :=
    nested_owned_reference_entry_transfer s (fun t=>u t i) (fun t=>u t j) (fun t=>θ t i) (fun t=>θ t j)
      a E l h sp (fun t=>up t i) (fun t=>up t j) (fun t=>tp t i) (fun t=>tp t j) ap lp h0
      (fun t=>lo t i) (fun t=>hi t j) L
  have coarse (i j : Fin (2+b)) (C : NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j)
      (fun t=>N t i) (fun t=>N t j))
      (E0 : ∀ t,realAbs (E t)≤H*(s t*s t)*N t i*N t j) :
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0 := by
    obtain ⟨la,ai,aj,L,P,lp,aip,ajp,L0,lo,hi,nL,nP,room⟩ := C.gauges
    apply transfer
    exact scaled_same_owner_entries_vanish s la ai aj _ _ _ _ L P E H
      sp lp aip ajp (fun t=>up t i) (fun t=>up t j) (fun t=>n0 t i) (fun t=>n0 t j)
      H0 L0 lo hi nL nP E0 room
  by_cases g : pairRegularGroup i=pairRegularGroup j
  · let P := fun (i j : Fin (2+b))=>pairRegularGroup i=pairRegularGroup j→
      (∀ t,realAbs (E t)≤H*(s t*s t)*N t i*N t j)→
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0
    suffices S : ∀ i j,P i j from S i j g c
    refine Fin.addCases (m:=2) (n:=b) (motive:=fun i=>∀ j,P i j) ?_ ?_
    · intro i
      refine Fin.addCases (m:=2) (n:=b) (motive:=P (pairRegularA i)) ?_ ?_
      · exact fun j _ cb=>coarse _ _ (coA i j) cb
      · intro j g
        change pairRegularGroup (pairRegularA i)=pairRegularGroup (pairRegularB j) at g
        have X : (0:Fin (b+1))=j.succ := by simpa only [pairRegularGroup,pairRegular_A,pairRegular_B] using g
        exact False.elim (Fin.succ_ne_zero j X.symm)
    · intro i
      refine Fin.addCases (m:=2) (n:=b) (motive:=P (pairRegularB i)) ?_ ?_
      · intro j g
        change pairRegularGroup (pairRegularB i)=pairRegularGroup (pairRegularA j) at g
        have X : i.succ=(0:Fin (b+1)) := by simpa only [pairRegularGroup,pairRegular_A,pairRegular_B] using g
        exact False.elim (Fin.succ_ne_zero i X)
      · intro j g
        change pairRegularGroup (pairRegularB i)=pairRegularGroup (pairRegularB j) at g
        have X : i.succ=j.succ := by simpa only [pairRegularGroup,pairRegular_B] using g
        have e : i=j := Fin.succ_inj.mp X
        subst j
        intro co
        exact transfer _ _ (nested_owned_same_singleton_gram s _ _ E H sp
          (fun t=>up t (pairRegularB i)) co (shr _))
  · have ij : i≠j := fun h=>g (congrArg pairRegularGroup h)
    obtain ⟨g',h',η,lo',hi',C,gp,hp,ηp,lop,hi0,C0,lo1,hi1,bd,room⟩ := (sh i j g).gauges
    exact nested_owned_sharp_pair_limit s g' h' η (fun t=>u t i) (fun t=>u t j)
      (fun t=>θ t i) (fun t=>θ t j) a E (fun t=>K-dot (Z t i) (Z t j))
      G C lo' hi' l h sp gp hp ηp (fun t=>up t i) (fun t=>up t j)
      (fun t=>tp t i) (fun t=>tp t j) ap G0 C0 lop hi0 lp h0
      lo1 hi1 (fun t=>lo t i) (fun t=>hi t j) (e ij) bd room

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
