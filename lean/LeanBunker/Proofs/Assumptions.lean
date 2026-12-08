/-
  LeanBunker.Proofs.Assumptions — every hypothesis the layer-② proofs rely on that the program
  itself does not check at run time, in one place, each with a one-line justification.

  Two kinds:
  * deployment / cryptographic assumptions that no theorem here can state over lean-svm (a
    program's code is outside its model; a CPI's callee is the state's handler functions):
    recorded as `Assumption` entries (`entries` below), NOT used as Lean hypotheses and NOT
    discharged;
  * hypotheses that do appear in theorem statements: named `Prop`s, each with its justification.
    A theorem that takes one of these as an argument holds only where it holds.

  Nothing here is a Lean `axiom`; the census checks that.
-/
import LeanBunker.Model.Step
import LeanSVM

open LeanSVM

namespace LeanBunker.Proofs.Assumptions

/-- A recorded assumption: what is assumed, why, and whether anything discharges it. -/
structure Assumption where
  name : String
  statement : String
  justification : String
  discharged : Bool

/-- **Deployment (mandatory, not discharged).** -/
def verifier_program_is_falcon_verify : Assumption where
  name := "verifier_program_is_falcon_verify"
  statement := "The code at VERIFIER_ID is falcon-verify at the recorded sha256 and is not \
    upgraded."
  justification := "Nothing on chain enforces it: the devnet deploy is upgradeable, and lean-svm \
    models a CPI's callee as arbitrary functions of (memory, invocation), not as code \
    (cpiHandler: return code and writes; cpiReturnDataHandler: return data), so the proofs show \
    only that the bunker CALLS VERIFIER_ID and CHECKS what it reads back, never what VERIFIER_ID \
    runs."
  discharged := false

/-- **Cryptographic (I6).** -/
def falcon_signature_bound_to_nonce : Assumption where
  name := "falcon_signature_bound_to_nonce"
  statement := "A Falcon signature accepted for (key, nonce, hash) is accepted at no other nonce \
    (the `honly` hypothesis of Model.I6_no_signature_across_executions, as `SigOnlyAt` below)."
  justification := "The signed approval message contains the nonce, so another nonce means another \
    message; accepting it would be a Falcon forgery (EUF-CMA), which is assumed infeasible."
  discharged := false

/-- **Runtime memory layout (lean-svm does not model it).** -/
def accounts_above_stack : Assumption where
  name := "accounts_above_stack"
  statement := "Account data (from ACC_MEM_LO = 0x400000000) lies above every stack address, and \
    no region the proofs read wraps past 2^64 (hypotheses `hlo`, `hnw` of VerifierPin; `hv`, \
    `hd`, `hn`, `hp` and their no-wrap companions of Custody and Nonce; the premises \
    `VerifyInputsAbove` / `PrepareInputAbove` of the VerdictOrigin data-bytes conjuncts; the \
    bunker, `progId`, `hash`, `sig` and verifier hypotheses of \
    verifySlot_ok_only_if_verifier_answered_one and of its approve / propose corollaries)."
  justification := "Agave maps the input region at 0x400000000 and the stack at 0x200000000; \
    lean-svm's flat memory has no regions, so the proofs take the ordering as a hypothesis."
  discharged := false

/-- **Runtime stack bound (lean-svm does not model it).** -/
def stack_has_room : Assumption where
  name := "stack_has_room"
  statement := "When a function allocates n stack bytes, the stack pointer is at least n \
    (hypotheses `hsp`: 1896 for cpiVerify, 976 for cpiPrepare, 168 for the Custody \
    theorems, 776 for execute_success_bumps_nonce, 2016 = 120 + 1896 for \
    verifySlot_ok_only_if_verifier_answered_one, 2136 = 120 + 2016 for its approve / propose \
    corollaries)."
  justification := "On Agave an SBF stack overflow aborts the transaction (no effect); lean-svm's \
    stackAlloc subtracts with wraparound, so the proofs exclude the wrap by hypothesis."
  discharged := false

/-- **ASSUMPTION on callee behaviour (not enforced by the runtime).** -/
def callee_proposes_no_nonce_change : Assumption where
  name := "callee_proposes_no_nonce_change"
  statement := "ASSUMPTION: the CPI callee model (the state's cpiHandler) proposes no change to \
    the bunker's nonce bytes, for every memory and invocation (hypothesis `hcallee` of \
    execute_success_bumps_nonce)."
  justification := "Stronger than the Agave rule, and not enforced: neither Agave nor lean-svm \
    stops a callee from PROPOSING such a change, they only restrict which proposed bytes are \
    committed (the callee-writable windows). Agave's ownership rule would keep the bunker's data \
    out of those windows only for a callee other than the bunker program, i.e. only if the \
    stake CPI's target is pinned to STAKE_PROGRAM_ID, which is NOT proved. Replacing this with a \
    window-disjointness hypothesis the runtime does enforce was not done."
  discharged := false

/-- **Runtime rule (Agave `MAX_RETURN_DATA`; lean-svm does not enforce it on a callee).** -/
def callee_return_data_within_max : Assumption where
  name := "callee_return_data_within_max"
  statement := "Return data the CPI callee model (the state's cpiReturnDataHandler) gives is at \
    most 1024 bytes, for every memory and invocation (hypothesis `hmax` of \
    cpiVerify_true_only_if_verifier_answered_one, as `ReturnDataWithinMax` below)."
  justification := "Agave's sol_set_return_data rejects data longer than MAX_RETURN_DATA = 1024 \
    bytes (lean-svm's sysSetReturnData too), so no callee can leave more; lean-svm's \
    cpiReturnDataHandler is an arbitrary function. The proof uses only that the data is shorter \
    than 2^64 bytes (the bunker compares the length as a u64)."
  discharged := false

/-- Every recorded assumption, for the docs and the report. -/
def entries : List Assumption :=
  [verifier_program_is_falcon_verify, falcon_signature_bound_to_nonce, accounts_above_stack,
    stack_has_room, callee_proposes_no_nonce_change, callee_return_data_within_max]

/-- The hypothesis `hmax`, named: every return data the callee model `r` gives is at most
    `MAX_RETURN_DATA = 1024` bytes. Justification: `callee_return_data_within_max`. -/
def ReturnDataWithinMax
    (r : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) : Prop :=
  ∀ mem inv pid rdata, r mem inv = some (pid, rdata) → rdata.length ≤ 1024

/-- The I6 hypothesis `honly`, named: the oracle accepts `σ` for key `k` and hash `hash` only at
    nonce `N`. Justification: `falcon_signature_bound_to_nonce`. -/
def SigOnlyAt {T : Model.Sorts} (o : Model.Oracle T) (k : T.Key) (hash : T.Hash) (σ : T.Sig)
    (N : Nat) : Prop :=
  ∀ n, o.valid k n hash σ = .ok true → n = N

end LeanBunker.Proofs.Assumptions
