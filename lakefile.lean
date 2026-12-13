import Lake
open Lake DSL System

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"@"v4.35.0"

package «evmyul» {
  moreLeanArgs := #["-DautoImplicit=false", "-DwarningAsError=true"]
  moreServerOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]
}

def sha2Commit : String := "565f65009bdd98267361b17d50cddd7c9beb3e6c"

def cloneWithCache (pkg : NPackage __name__) (dirname url rev : String) : FetchM (Job GitRepo) := do
  let repoDir : GitRepo := ⟨pkg.dir / dirname⟩
  if !(← repoDir.dir.pathExists) then
    dbg_trace s!"Cloning: {url}"
    GitRepo.clone url repoDir
  let head := (← repoDir.captureGit #["rev-parse", "HEAD"]).trimAscii.toString
  if head != rev then
    repoDir.checkoutDetach rev
  let verified := (← repoDir.captureGit #["rev-parse", "HEAD"]).trimAscii.toString
  if verified != rev then
    error s!"Expected {dirname} at commit {rev}, found {verified}"
  return pure repoDir

target cloneSha2 pkg : GitRepo :=
  cloneWithCache pkg "sha2" "https://github.com/amosnier/sha-2.git" sha2Commit

abbrev compiler := "cc"

target ffi.o pkg : FilePath := do
  let sha2 ← (← cloneSha2.fetch).await
  let oFile := pkg.buildDir / "ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "EvmYul" / "FFI" / "ffi.c"
  let weakArgs := #[
    "-I", (← getLeanIncludeDir).toString,
    "-I", sha2.dir.toString
  ]
  buildO oFile srcJob weakArgs #["-fPIC", "-O3"] compiler getLeanTrace

def buildFFILib (pkg : Package) (repo : GitRepo) (fileName : String) : FetchM (Job FilePath) := do
  let srcJob ← inputTextFile <| repo.dir / fileName |>.addExtension "c"
  let oFile := pkg.buildDir / fileName |>.addExtension "o"
  let includeArgs := #["-I", repo.dir.toString]
  buildO oFile srcJob includeArgs #["-fPIC", "-O3"] compiler getLeanTrace

target sha256.o pkg : FilePath := do
  let sha2 ← (← cloneSha2.fetch).await
  buildFFILib pkg sha2 "sha-256"

target libleanffi pkg : Dynlib := do
  let sha256O ← sha256.o.fetch
  let ffiO ← ffi.o.fetch
  let name := nameToSharedLib "leanffi"
  buildLeanSharedLib "leanffi" (pkg.sharedLibDir / name) #[sha256O, ffiO] #[]

lean_lib «EvmYulYul»

lean_lib «EvmYulEVM»

lean_lib «EvmYulProofs»

lean_lib «Conform» where
  globs := #[.submodules `Conform]
  extraDepTargets := #[`libleanffi]

@[default_target]
lean_lib «EvmYul»

@[test_driver]
lean_exe «conform» where
  root := `Conform.Main
  moreLinkObjs := #[sha256.o, ffi.o]

lean_exe «yulSemanticsTests» where
  root := `EvmYul.Yul.YulSemanticsTests.Main
