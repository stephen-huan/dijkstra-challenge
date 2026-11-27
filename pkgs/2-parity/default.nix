{ stdenv
, leanPackages
, bubblewrap
, gitMinimal
, which
}:

stdenv.mkDerivation {
  name = "2-parity";
  src = ../../2-parity;

  strictDeps = true;
  __structuredAttrs = true;
  preferLocalBuild = true;

  doCheck = true;

  nativeCheckInputs = [ leanPackages.lean4 bubblewrap gitMinimal which ];

  checkPhase = ''
    runHook preCheck

    lake comparator

    runHook postCheck
  '';

  installPhase = ''
    runHook preInstall

    touch $out

    runHook postInstall
  '';
}
