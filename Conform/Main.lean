import Conform.TestRunner
import EvmYul.FFI.ffi

def TestsSubdir : System.FilePath := "BlockchainTests"
def isTestFile (file : System.FilePath) : Bool := file.extension.option false (· == "json")

def logFile (phase : Nat) : System.FilePath := s!"tests_{phase}.txt"

open EvmYul.Conform in
instance : ToString TestResult where
  toString tr := tr.elim "Success." id

open EvmYul.Conform in
def log (testFile : System.FilePath) (testName : String) (result : TestResult) (phase : Nat := 0) : IO Unit :=
  IO.FS.withFile (logFile phase) .append λ h ↦ h.putStrLn s!"{testFile.fileName.getD testFile.toString}[{testName}] - {result}\n"

def directoryBlacklist : List System.FilePath := []

def fileBlacklist : List System.FilePath := []

def testFiles (root               : System.FilePath)
              (directoryBlacklist : Array System.FilePath := #[])
              (fileBlacklist      : Array System.FilePath := #[])
              (testBlacklist      : Array String := #[])
              (testWhitelist      : Array String := #[])
              (phase              : Nat)
              (threads            : Nat := 1)
              (timed              : Bool := false) : IO (Nat × Array String) := do
  let threads := max threads 1
  let isToBeTested (testname : String) : Bool :=
    let whitelist := testWhitelist
    let blacklist := testBlacklist ++ EvmYul.Conform.GlobalBlacklist
    testname ∉ blacklist ∧ (whitelist.isEmpty ∨ testname ∈ whitelist)

  let testFiles ←
    Array.filter isTestFile <$>
      System.FilePath.walkDir root (pure <| · ∉ directoryBlacklist)

  let testFiles := testFiles.filter (· ∉ fileBlacklist)

  let mut discardedFiles : Array EvmYul.Conform.TestId := #[]
  let mut numSuccess := 0

  if ←System.FilePath.pathExists (logFile phase) then IO.FS.removeFile (logFile phase)

  let testJsons ← testFiles.mapM Lean.Json.fromFile
  let testNames : Array (System.FilePath × Array String) :=
    testJsons.zip testFiles |>.map
      λ (json, filepath) ↦
        match json.getObj? with
        | .error _ => panic! "Malformed test json."
        | .ok x => (filepath, x.keysArray |>.filter isToBeTested)

  let mut tasks : Array (Task _) := .empty
  let mut thread := 0
  let mut tests : Array (Array (System.FilePath × String)) := .replicate threads #[]

  IO.println s!"Scheduling tests for parallel execution..."
  for (path, names) in testNames do
    for name in names do
      tests := tests.set! thread (tests[thread]! |>.push (path, name))
      thread := thread + 1; thread := thread % threads
  for i in [0:threads] do
    tasks := tasks.push (←IO.asTask <| EvmYul.Conform.processTests tests[i]! (if timed then .some i else .none))

  let mut failedTests : Array String := .empty

  IO.println s!"Scheduled {tests.foldl (· + ·.size) 0} tests on {threads} thread{if threads == 1 then "" else "s"}."
  IO.println s!"Running..."
  let testResults ← tasks.mapM (IO.wait · >>= IO.ofExcept)
  for (discarded, batch) in testResults do
    discardedFiles := discardedFiles.append discarded
    for ((file, test), res) in batch do
      log file test res phase
      if res.isNone
      then numSuccess := numSuccess + 1
      else failedTests := failedTests.push s!"{file.fileName.getD file.toString}[{test}]"
  return (numSuccess, failedTests)

def nproc : IO Nat := do
  if let some raw ← IO.getEnv "NUMBER_OF_PROCESSORS" then
    if let some n := raw.trimAscii.toNat? then
      return max n 1
  try
    let out ← IO.Process.output { cmd := "nproc", stdin := .null }
    if out.exitCode != 0 then return 1
    return max (out.stdout.trimAscii.toNat? |>.getD 1) 1
  catch _ =>
    return 1

def main (args : List String) : IO UInt32 := do
  let (NumThreads, cliWhitelist) ←
    match args.head? >>= String.toNat? with
    | some n => pure (max n 1, (args.drop 1).toArray)
    | none => pure (max (← nproc) 1, args.toArray)

  let ExpectedToFail : Std.HashSet String := ∅

  let DelayFiles : Array String :=
    #["static_Call50000bytesContract50_2_d1g0v0_Cancun",
      "static_Call50000bytesContract50_2_d0g0v0_Cancun",
      "static_Call50000bytesContract50_3_d1g0v0_Cancun",
      "static_Call50000_sha256_d0g0v0_Cancun",
      "static_Call50000_sha256_d1g0v0_Cancun",
      "CALLBlake2f_MaxRounds_d0g0v0_Cancun",
      "SuicideIssue_Cancun"]

  let printResults (result : Nat × Array String) : IO (Nat × Array String) := do
    let (success, failure) := result
    let total := success + failure.size
    let rate := if total == 0 then 0.0 else (success.toFloat / total.toFloat) * 100.0
    IO.println s!"Total tests: {total}"
    IO.println s!"The post was NOT equal to the resulting state: {failure.size}"
    IO.println s!"Succeeded: {success}"
    IO.println s!"Success rate of: {rate}"
    IO.println s!"Failed tests:\n{failure}"
    return (success, failure)

  if !cliWhitelist.isEmpty then
    let (success, failed) ← testFiles (root := "EthereumTests/BlockchainTests/")
                                      (testWhitelist := cliWhitelist)
                                      (phase := 1)
                                      (threads := NumThreads) >>= printResults
    return if success + failed.size != 0 && failed.isEmpty then 0 else 1

  IO.println s!"Phase 1/3 - No performance tests."
  let (success₁, failed₁) ← testFiles (root := "EthereumTests/BlockchainTests/")
                                      (directoryBlacklist := #["EthereumTests/BlockchainTests//GeneralStateTests/VMTests/vmPerformance"])
                                      (testBlacklist := DelayFiles)
                                      (phase := 1)
                                      (threads := NumThreads) >>= printResults

  IO.println s!"Phase 2/3 - Performance tests only."
  let (success₂, failed₂) ← testFiles (root := "EthereumTests/BlockchainTests/GeneralStateTests/VMTests/vmPerformance/")
                                      (phase := 2)
                                      (threads := NumThreads) >>= printResults

  IO.println s!"Phase 3/3 - Individually scheduled tests."
  let (success₃, failed₃) ← testFiles (root := "EthereumTests/BlockchainTests/")
                                      (testWhitelist := DelayFiles)
                                      (phase := 3)
                                      (threads := NumThreads) >>= printResults

  let totalExecuted :=
    success₁ + failed₁.size + success₂ + failed₂.size + success₃ + failed₃.size
  let allFailed := Std.HashSet.ofArray (failed₁ ++ failed₂ ++ failed₃)
  let unexpectedFailures := allFailed.diff ExpectedToFail
  let unexpectedPasses := ExpectedToFail.diff allFailed
  return if totalExecuted != 0 && unexpectedFailures.isEmpty && unexpectedPasses.isEmpty then 0 else 1
