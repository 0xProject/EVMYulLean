import EvmYul.PerformIO

namespace EvmYul

def runPython (script input : String) : String :=
  totallySafePerformIO <| IO.Process.run { cmd := "python3", args := #[script] } (some input)

end EvmYul
