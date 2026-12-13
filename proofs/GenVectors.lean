import HttpServerSpec
def main : IO Unit := do
  for (name, text) in HttpServerSpec.allGenerated do
    IO.FS.writeFile ("../test/" ++ name) text
