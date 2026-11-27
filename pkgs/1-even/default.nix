{ stdenv
, leanPackages
, bubblewrap
, gitMinimal
, which
}:

stdenv.mkDerivation {
  name = "1-even";
  src = ../../1-even;

  strictDeps = true;
  __structuredAttrs = true;
  preferLocalBuild = true;

  doCheck = true;

  nativeCheckInputs = [ leanPackages.lean4 bubblewrap gitMinimal which ];

  checkPhase = ''
    runHook preCheck

    lake comparator --paranoid

    runHook postCheck
  '';

  installPhase = ''
    runHook preInstall

    touch $out

    runHook postInstall
  '';
}
