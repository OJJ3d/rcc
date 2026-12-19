@echo off
wsl.exe -e sh -c "exec ~/work/rcc-headed/desktop/run amd64"
if errorlevel 1 pause
